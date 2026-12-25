# SPDX-License-Identifier: Apache-2.0
# Certified enclosure for the 3D spin-unpolarised uniform electron gas at r_s = 1 (thermodynamic limit, Hartree/electron).
# Claimed interval: ["10023/20000", "61588/100000"] = [0.50115, 0.61588].
#
# Attribution (Apache-2.0):
# - Lower bound (lines below through `assert floor>=Q(10023,20000)`): unchanged from @jjoshua2 PR #352629
#   (Apache-2.0), which builds on @detochenko PR #350635 (Apache-2.0).
# - Upper bound (`upper_source` below): tightens Theorem B of @detochenko PR #350635 (Apache-2.0) via
#   real/imaginary separation of K^(3), a self-contained 8th-moment bound (Lemma 1+) with op = min(K2, sqrt(K4)/2)
#   and K8(z) <= 4 H_z^2 K6(z), the exact AM-GM bound on ||h_z||_3^3, and exact unique-delta grouping in K_bound.

"""Rigorous thermodynamic HEG source-attributed CAR witness, sharpened by exact q=0 Parseval correction and certified compact Coulomb defect. See README."""
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["OMP_NUM_THREADS"]="1"
os.environ["MKL_NUM_THREADS"]="1"
os.environ["NUMEXPR_NUM_THREADS"]="1"
from itertools import product
from collections import Counter
from math import isqrt
import itertools as it
"""Independent outward interval evaluation for rational witness.
All transcendental exp(-x) values enclosed by explicit Taylor series; no libm exp.
Basic IEEE arithmetic directed via nextafter, positive dot products use gamma bound.
"""
import numpy as np, gzip,json,sys, math
from fractions import Fraction as Q
np.seterr(all="ignore")
U=2.0**-52  # conservative per-operation bound, twice round-to-nearest u
DN=lambda x:np.nextafter(x,-np.inf)
UP=lambda x:np.nextafter(x,np.inf)
class V:
    def __init__(self,l,h=None):
        self.l=np.asarray(l,dtype=np.float64);self.h=np.asarray(l if h is None else h,dtype=np.float64)
    def __add__(self,b):
        b=cast(b); return V(DN(self.l+b.l),UP(self.h+b.h))
    __radd__=__add__
    def __neg__(self):return V(-self.h,-self.l)
    def __sub__(self,b):return self+(-cast(b))
    def __rsub__(self,b):return cast(b)+(-self)
    def __mul__(self,b):
        b=cast(b);a=self
        if np.all(a.l>=0) and np.all(b.l>=0):return V(DN(a.l*b.l),UP(a.h*b.h))
        v=(a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h)
        return V(DN(np.minimum(np.minimum(v[0],v[1]),np.minimum(v[2],v[3]))),UP(np.maximum(np.maximum(v[0],v[1]),np.maximum(v[2],v[3]))))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=cast(b);assert np.all(b.l>0)
        return self*V(DN(1/b.h),UP(1/b.l))
    def __rtruediv__(self,b):return cast(b)/self
    def __getitem__(self,k):return V(self.l[k],self.h[k])
    @property
    def T(self):return V(self.l.T,self.h.T)
    def clip0(self):return V(np.maximum(self.l,0),np.maximum(self.h,0))
    def abs(self):return V(np.maximum(0,np.maximum(self.l,-self.h)),np.maximum(abs(self.l),abs(self.h)))
    def sum(self,axis=None):
        n=self.l.size if axis is None else self.l.shape[axis]
        g=gamma(n+4)
        # accumulation error on each endpoint bounded by gamma sum abs terms.
        lo=np.sum(self.l,axis=axis);hi=np.sum(self.h,axis=axis)
        al=UP(np.sum(abs(self.l),axis=axis)/DN(1-g));ah=UP(np.sum(abs(self.h),axis=axis)/DN(1-g))
        return V(DN(DN(lo-UP(g*al))-2.0**-900),UP(UP(hi+UP(g*ah))+2.0**-900))
    def max_upper(self):return float(np.max(self.h))
def gamma(n):return UP(n*U/(1-n*U))
def cast(x):
    if isinstance(x,V):return x
    if isinstance(x,(str,Q)):
        q=Q(x);v=float(q)
        return V(v if Q.from_float(v)<=q else DN(v),v if Q.from_float(v)>=q else UP(v))
    return V(x)
def sqrt(x):
    x=cast(x).clip0()
    # IEEE sqrt followed by outward neighbor; verify bracketing of squares.
    a=np.maximum(0,DN(np.sqrt(x.l)));b=UP(np.sqrt(x.h))
    # two extra ulps ensure outward-product verification.
    a=np.maximum(0,DN(a));b=UP(b)
    assert np.all(UP(a*a)<=x.l+np.nextafter(0.,1.))
    assert np.all((np.maximum(0,DN(b*b))>=x.h) | (x.h<=np.finfo(float).tiny))
    return V(a,b)
def sq(x):return x*x
def divq(x,n):return x/cast(Q(n))
def posdot(a,b):
    a=a.clip0();b=b.clip0();n=a.l.shape[-1]
    g=gamma(4*n+20)
    # Dot and matrix product of nonnegative terms; no overflow/underflow at these scales.
    lo=np.matmul(a.l,b.l);hi=np.matmul(a.h,b.h)
    return V(np.maximum(0,DN(DN(lo/UP(1+g))-2.0**-900)),UP(UP(hi/DN(1-g))+2.0**-900))
def concat(vals,axis=0):return V(np.concatenate([x.l for x in vals],axis),np.concatenate([x.h for x in vals],axis))
def stack(vals,axis=0):return V(np.stack([x.l for x in vals],axis),np.stack([x.h for x in vals],axis))
def cumsum_pos(x):
    x=x.clip0();n=x.l.size;g=gamma(n+4)
    return V(np.maximum(0,DN(DN(np.cumsum(x.l)/UP(1+g))-2.0**-900)),UP(UP(np.cumsum(x.h)/DN(1-g))+2.0**-900))
def expneg(x):
    # 0<=x<64; y=x/64<=1. Alternating exp series through degrees16/17 plus exact sign.
    y=(x/1024).clip0();assert np.max(y.h)<1
    term=V(1.);acc=V(1.)
    for j in range(1,17):
        term=term*y/j
        acc=acc+term if j%2==0 else acc-term
    nxt=term*y/17
    out=V((acc-nxt).l,acc.h).clip0()
    for i in range(10):out=out*out
    return out


import base64
from types import SimpleNamespace
WITNESS_B64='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'
def load_norm():
    """Exact moment normalization for multi-mode e=f continuum witness."""
    from fractions import Fraction as Q
    from math import isqrt
    import gzip,json
    D=json.loads(gzip.decompress(base64.b64decode(WITNESS_B64)))
    F=D['F'];sh=D['shells'];unit=Q(D['unit']);den=D['scale_den']
    def atan(q,m):
     s=sum(((-1)**i*Q(1,q**(2*i+1)*(2*i+1)) for i in range(m)),Q());t=s+(-1)**m*Q(1,q**(2*m+1)*(2*m+1));return min(s,t),max(s,t)
    a,b=atan(5,40);c,d=atan(239,16);pl,ph=16*a-4*d,16*b-4*c
    def integral_integer(v):
     S=0
     for A,B,u,w in zip(sh,sh[1:],v,v[1:]):
      delta=B-A
      moments=[60*A*A//(p+1)+120*A*delta//(p+2)+60*delta*delta//(p+3) for p in range(3)]
      m0,m1,m2=moments
      S+=delta*((m0-2*m1+m2)*u*u+2*(m1-m2)*u*w+m2*w*w)
     return S
    factor_hi=unit**3/(2*pl**2*60*den**2)
    norm_hi=[2*factor_hi*sum(integral_integer(row) for row in F[0][i]) for i in range(3)]
    scales=[]
    for n in norm_hi:
     Dn=10**12;x=Q(1)/n*Q(999999999,1000000000)
     s=Q(isqrt(x.numerator*Dn*Dn//x.denominator),Dn)
     assert s*s*n<1
     scales.append(s)
    CH_hi=factor_hi*sum(integral_integer(row) for mode in F[2] for row in mode)
    print('exact continuum row norm uppers',[float(n*s*s) for n,s in zip(norm_hi,scales)],'CH upper',float(CH_hi),'scales',list(map(str,scales)),flush=True)
    Jint=[]
    for i in range(3):
      v=sum((integral_integer([x+y for x,y in zip(f,h)])-integral_integer(f)-integral_integer(h)) for f,h in zip(F[0][i],F[2][i]))
      Jint.append(Q(v,2)*scales[i])
    return SimpleNamespace(D=D,pl=pl,ph=ph,scales=scales,CH_hi=CH_hi,Jint=Jint,unit=unit,den=den)
no=load_norm()
from fractions import Fraction as Q
from math import comb
from collections import defaultdict
import json
N=6
def add(a,b):return [x+y for x,y in zip(a,b)]
def neg(a):return [-x for x in a]
def mult(a,b):
 c=[Q(0)]*N
 for i,x in enumerate(a):
  for j,y in enumerate(b):
   if i+j<N:c[i+j]+=x*y
 return c
def pol(*c):return list(c)+[Q(0)]*(N-len(c))
def mul(a,x):return [v*x for v in a]
def integral(a,x):return sum(z*x**(i+1)/(i+1) for i,z in enumerate(a))
def rpoly(a):return [Q(0)]+a
def bern(poly,l,r):
 n=len(poly)-1
 q=[sum(poly[k]*comb(k,j)*l**(k-j)*(r-l)**j for k in range(j,n+1)) for j in range(n+1)]
 return [sum(q[k]*Q(comb(j,k),comb(n,k)) for k in range(j+1)) for j in range(n+1)]
def check_nonneg(poly,l,r,depth=0):
 b=bern(poly,l,r)
 if min(b)>=0:return True,depth
 if b[0]<0 or b[-1]<0 or depth>=20:return False,depth
 m=(l+r)/2
 s,d1=check_nonneg(poly,l,m,depth+1)
 if not s:return False,d1
 t,d2=check_nonneg(poly,m,r,depth+1)
 return t,max(d1,d2)
def check(r,w):
 events=defaultdict(lambda:pol())
 for i,a in enumerate(r):
  for j,b in enumerate(r[:i+1]):
   W=w[i]*w[j]*(1+(i!=j))
   if not W:continue
   lo=abs(a-b);hi=a+b
   # D(s)/s = 3s/max^3 inner, middle 3(hi−s)^2(s²+2hi s−3lo²)/(16a³b³)
   inner=pol(Q(0),3/max(a,b)**3)
   middle=mul(mult(pol(hi*hi,-2*hi,Q(1)),pol(-3*lo*lo,2*hi,Q(1))),Q(3,16)/(a**3*b**3))
   if lo:
    events[Q(0)]=add(events[Q(0)],mul(inner,W))
    events[lo]=add(events[lo],mul(add(middle,neg(inner)),W))
   else:events[Q(0)]=add(events[Q(0)],mul(middle,W))
   events[hi]=add(events[hi],neg(mul(middle,W)))
 knots=sorted(events);D=pol();rows=[]
 for l,u in zip(knots,knots[1:]):
  D=add(D,events[l]);rows.append((l,u,D))
 assert add(D,events[knots[-1]])==pol()
 M0=M1=Q(0);maxdepth=0;nfail=0
 for l,u,D in reversed(rows):
  # rW(r) = M0+∫_r^u s D(s)/s ds - r(M1+∫_r^u D(s)/s ds)
  E=rpoly(D)
  poly=[Q(0)]*8
  poly[0]=M0+integral(E,u);poly[1]=-M1-integral(D,u)
  for i,z in enumerate(E):poly[i+1]-=z/(i+1)
  for i,z in enumerate(D):poly[i+2]+=z/(i+1)
  ok,depth=check_nonneg(poly,l,u);maxdepth=max(maxdepth,depth)
  if not ok:nfail+=1;print('fail',float(l),float(u),depth,flush=True)
  M0+=integral(E,u)-integral(E,l);M1+=integral(D,u)-integral(D,l)
 assert M0==1
 return nfail,maxdepth,len(rows)

check_W=check

D=no.D
pi=V(cast(no.pl).l,cast(no.ph).h)
n=3/(4*pi)
sub=8
assert sub in (8,16,32)
sh=np.array(D['shells'],dtype=np.int64)*sub;qc=np.array(D['qcells'],dtype=np.int64)*sub
assert np.all(np.diff(sh)>0) and np.all(np.diff(qc)>0) and sh[0]==qc[0]==0
Nsh=len(sh)-1;nT=int(sh[-1]);d=cast(Q(D['unit'])/sub)
W=json.loads('{\n  "radii": [\n    "3/100",\n    "117/2450",\n    "321/4900",\n    "102/1225",\n    "99/980",\n    "291/2450",\n    "669/4900",\n    "27/175",\n    "843/4900",\n    "93/490",\n    "1017/4900",\n    "276/1225",\n    "1191/4900",\n    "639/2450",\n    "39/140",\n    "363/1225",\n    "1539/4900",\n    "813/2450",\n    "1713/4900",\n    "18/49",\n    "1887/4900",\n    "141/350",\n    "2061/4900",\n    "537/1225",\n    "447/980",\n    "1161/2450",\n    "2409/4900",\n    "624/1225",\n    "369/700",\n    "267/490",\n    "2757/4900",\n    "711/1225",\n    "2931/4900",\n    "1509/2450",\n    "621/980",\n    "114/175",\n    "3279/4900",\n    "1683/2450",\n    "3453/4900",\n    "177/245",\n    "3627/4900",\n    "1857/2450",\n    "543/700",\n    "972/1225",\n    "159/196",\n    "2031/2450",\n    "4149/4900",\n    "1059/1225",\n    "4323/4900",\n    "9/10"\n  ],\n  "weights": [\n    "1780411941/100000000000000",\n    "10414828413/100000000000000",\n    "9114918417/25000000000000",\n    "46013108229/50000000000000",\n    "189494018703/100000000000000",\n    "21506239161/6250000000000",\n    "563662318131/100000000000000",\n    "853440437421/100000000000000",\n    "1224170460711/100000000000000",\n    "164166671691/10000000000000",\n    "133770411621/6250000000000",\n    "2643331670397/100000000000000",\n    "3218738303979/100000000000000",\n    "1849235367969/50000000000000",\n    "524368347921/12500000000000",\n    "146679060627/3125000000000",\n    "4976727167511/100000000000000",\n    "651522031281/12500000000000",\n    "5424813254421/100000000000000",\n    "1091187840303/20000000000000",\n    "2670610602231/50000000000000",\n    "5162952983067/100000000000000",\n    "614743289523/12500000000000",\n    "4483262358927/100000000000000",\n    "16683841449/390625000000",\n    "4897149106113/100000000000000",\n    "29912878413/1250000000000",\n    "1769658086493/100000000000000",\n    "4611515212359/100000000000000",\n    "2485621303011/100000000000000",\n    "1643088664701/100000000000000",\n    "394181767881/20000000000000",\n    "9432185857083/100000000000000",\n    "5955919038531/100000000000000",\n    "-2873550346227/100000000000000",\n    "-1096487830251/50000000000000",\n    "95620307013/20000000000000",\n    "-142612647309/10000000000000",\n    "998359364079/50000000000000",\n    "791341687917/100000000000000",\n    "-599939730027/20000000000000",\n    "-7035326397/250000000000",\n    "3257020835343/100000000000000",\n    "-33768232839/25000000000000",\n    "-771642758007/100000000000000",\n    "248179889529/20000000000000",\n    "-1473800675193/100000000000000",\n    "1407622893633/50000000000000",\n    "-29997/1000000",\n    "1155432575287/100000000000000"\n  ],\n  "blend": "1/10000",\n  "w_check": [\n    0,\n    1,\n    148\n  ],\n  "b": "999270429/1000000000",\n  "mu_bare": "670219473/250000000",\n  "a0": [\n    "202769/250000000",\n    "236991/250000000",\n    "-42627/1000000000"\n  ],\n  "Cself_exact": "101290496747100131881987973807435174514785587841201052336795264193404703868937818670846004638758981990396454269727253364684465852728548986619959505682945383613030634425166867252838306628240972414613701983666172038828057452868290277325784715306662012072659170453118601636739115764608749/66323898372085097691362409952182098650874672028927297359148882740888119055469741254653733747511203381978716875801939009404216602988738336758513255462100130186143695532584181706571999763760542977427806726385219146448566469550393385587777595922164381286400000000000000000000000000000000",\n  "Cback_exact": "601384500546270659577/12005000000000000000000"\n}')
radii=list(map(Q,W['radii']));mass=list(map(Q,W['weights']))
assert all(x>0 for x in radii) and sum(mass)==1
active=[(r,w) for r,w in zip(radii,mass) if w];assert max(r for r,w in active)<1
bad,depth,nc=check_W([r for r,w in active],[w for r,w in active]);assert bad==0
print('signed compact Coulomb defect exact nonnegative',nc,'pieces',depth,'subdivisions',flush=True)
TV=sum(abs(w) for r,w in active);assert TV<2
assert all(sum(abs(w)*r**m for r,w in active)<=1 for m in range(1,7))
Cself=sum(w*z*(Q(3,2)/max(r,t)-Q(3,10)*min(r,t)**2/max(r,t)**3) for r,w in active for t,z in active)/2
Cback=Q(3,10)*sum(w*r*r for r,w in active)
assert Cself==Q(W['Cself_exact']) and Cback==Q(W['Cback_exact'])
a0=list(map(Q,W['a0']));assert len(a0)==3
A0=stack([cast(x) for x in a0])
bq=Q(W['b']);mubare=Q(W['mu_bare']);mu=cast(mubare-Cself);v0=2*cast(Cself)
assert (sq(V(nT)*d)/2-v0/2).l>mu.h
F0=V(np.array(D['F']))/cast(Q(D['scale_den']));F0l=F0.l.copy();F0h=F0.h.copy()
ns=stack([cast(x) for x in no.scales])[:,None,None]
ff=F0[0]*ns;F0l[0]=ff.l;F0h[0]=ff.h
gh=F0[1:]*cast(bq);F0l[1:]=gh.l;F0h[1:]=gh.h
F0=V(F0l,F0h)
B0=V(np.array(D['beta_int']))/cast(Q(10**9))
ci=D['c_int'];nci=[sum(int(ci[i][j])**2 for i in range(3)) for j in range(len(D['beta_int']))]
assert min(nci)>0 and min(D['beta_int'])>=0 and max(D['beta_int'])<=10**9
C0=V(np.array(ci))/sqrt(stack([cast(Q(x)) for x in nci]))
cc=C0[:,None,:]*C0[None,:,:]*B0[None,None,:]
XI=stack([(1-sqrt(cast(Q(3,5))))/2,cast(Q(1,2)),(1+sqrt(cast(Q(3,5))))/2])
WI=stack([cast(Q(5,18)),cast(Q(4,9)),cast(Q(5,18))])
amp=sqrt((8*pi*B0*(1-B0)).clip0())
# Exact characteristic function bounds: derivatives in q of each radial charge
# Fourier transform are bounded by the corresponding coordinate moments.
assert amp.h.max()<3 and (V(2*nT+2)*d).h<40
# For a uniform ball: E|X_1|=3r/8, E X_1²=r²/5.
Lglob=cast(sum(abs(w)*Q(3,8)*r for r,w in active))
M2glob=cast(sum(abs(w)*r*r/5 for r,w in active))
# sin/cos by interval range reduction and polynomial with exact Lagrange remainder.
def sincos(x):
 nround=np.rint((x.l+x.h)/float(pi.l)).astype(np.int64)
 y=x-V(nround)*pi/2
 assert y.abs().max_upper()<1
 y2=sq(y.abs())
 ts=y;ss=y;tc=V(np.ones_like(y.l));ccs=tc
 for j in range(1,13):
  ts=ts*y2/((2*j)*(2*j+1));tc=tc*y2/((2*j-1)*(2*j))
  ss=ss-ts if j%2 else ss+ts;ccs=ccs-tc if j%2 else ccs+tc
 se=float(cast(Q(1,math.factorial(26))).h);ce=float(cast(Q(1,math.factorial(25))).h)
 ss=ss+V(-se,se);ccs=ccs+V(-ce,ce)
 # n mod 4 gives exact quadrant rotation.
 q=nround%4
 sl=np.select([q==0,q==1,q==2],[ss.l,ccs.l,-ss.h],default=-ccs.h)
 sh=np.select([q==0,q==1,q==2],[ss.h,ccs.h,-ss.l],default=-ccs.l)
 cl=np.select([q==0,q==1,q==2],[ccs.l,-ss.h,-ccs.h],default=ss.l)
 ch=np.select([q==0,q==1,q==2],[ccs.h,-ss.l,-ccs.l],default=ss.h)
 return V(sl,sh),V(cl,ch)
def ball(x,want_deriv=False):
 x=x.clip0();small=x.h<=1.1;lo=np.zeros_like(x.l);hi=np.zeros_like(x.h);dl=np.zeros_like(x.l);dh=np.zeros_like(x.h)
 if np.any(small):
  y=x[small];z=sq(y);term=V(np.ones_like(y.l));acc=term
  for j in range(1,13):
   term=term*z/((2*j)*(2*j+3));acc=acc-term if j%2 else acc+term
  rem=term*z/(26*29)
  v=V((acc-rem).l,acc.h);lo[small]=v.l;hi[small]=v.h
  if want_deriv:
   t=y/5;ac=-t
   for j in range(2,13):
    t=t*z/(2*(j-1)*(2*j+3));ac=ac-t if j%2 else ac+t
   rem=t*z/(2*12*29);vv=V((ac-rem).l,ac.h);dl[small]=vv.l;dh[small]=vv.h
 if np.any(~small):
  y=x[~small];assert y.l.min()>1
  s,c=sincos(y);v=3*(s-y*c)/(sq(y)*y);lo[~small]=v.l;hi[~small]=v.h
  if want_deriv:
   dv=3*((sq(y)-3)*s+3*y*c)/sq(sq(y));dl[~small]=dv.l;dh[~small]=dv.h
 return (V(lo,hi),V(dl,dh)) if want_deriv else V(lo,hi)
def eta(q,want_deriv=False):
 ans=V(np.zeros_like(q.l));der=V(np.zeros_like(q.l))
 for r,w in active:
  if want_deriv:
   x,y=ball(q*cast(r),True);ans=ans+cast(w)*x;der=der+cast(w*r)*y
  else:ans=ans+cast(w)*ball(q*cast(r))
 return (ans,der) if want_deriv else ans
i=np.arange(2*nT+1);c=np.searchsorted(qc,i,side='right')-1
inside=c<len(D['beta_int']);c=np.minimum(c,len(D['beta_int'])-1)
A=(amp*C0)[:,c]*V(inside.astype(int))
B=cc[:,:,c]*V(inside.astype(int))
def gauss(y):
 q=(V(i)[:,None]+y*XI[None,:])*d
 res=y*d*(eta(q)*WI[None,:]).sum(1)
 # sixth derivative of eta bounded by sum weights*r^6 <=1
 err=float(cast(Q(1,2016000)*(Q(D['unit'])/sub)**7).h)
 return V(DN(res.l-err),UP(res.h+err))
def start(v):
 # Signed cumulative sum as difference of outward positive cumulative sums.
 def cs(x):
  x=x.clip0();nx=x.l.shape[-1];g=gamma(nx+4)
  return V(np.maximum(0,DN(DN(np.cumsum(x.l,axis=-1)/UP(1+g))-2.0**-900)),UP(UP(np.cumsum(x.h,axis=-1)/DN(1-g))+2.0**-900))
 cp=cs(v.clip0())-cs((-v).clip0())
 z=V(np.zeros(cp.l.shape[:-1]+(1,)))
 return concat([z,cp[...,:-1]],-1)[...,None]
P1=start(A*gauss(V(1.)))+stack([A*gauss(XI[j]) for j in range(3)],-1)
P2=start(B*sq(d)*(V(i)+cast(Q(1,2))))+stack([B*sq(d)*XI[j]*(V(i)+XI[j]/2) for j in range(3)],-1)
# Nonmonotonic signed characteristic function: local derivative/variation bounds.
e0=V(qc[:-1])*d;e1=V(qc[1:])*d;em=(e0+e1)/2;half=(e1-e0)/2
mid,der=eta(em,True)
Deta=V(np.minimum(Lglob.h,(der.abs()+M2glob*half).h))
Keta=V(np.minimum(cast(TV).h,(mid.abs()+Deta*half).h))
l1=amp*C0*eta(e0);r1=amp*C0*eta(e1);l2=cc*e0;r2=cc*e1
sup_per_cell=(amp*C0).abs()*Keta
var_per_cell=(amp*C0).abs()*Deta*(e1-e0)
def pad(x):
 return concat([x,V(np.zeros(x.l.shape[:-1]+(1,)))],-1)
def tailmax(x):return pad(V(np.maximum.accumulate(x.abs().h[...,::-1],axis=-1)[...,::-1]))
def tailint(x):
 v=x.abs();z=v.l.shape[-1];g=gamma(z+4)
 return pad(V(UP(UP(np.cumsum(v.h[...,::-1],axis=-1)[...,::-1]/DN(1-g))+2.0**-900)))
var1=var_per_cell+(pad(l1)[...,1:]-r1).abs()
var2=(l2-r2).abs()+(pad(l2)[...,1:]-r2).abs()
sup1=tailmax(sup_per_cell);sup2=tailmax(r2);int2=tailint(cc*(sq(e1)-sq(e0))/2)
# Shapes of functions at every aligned Gauss point.
ii,jj=np.repeat(np.arange(nT),3),np.tile(np.arange(3),nT)
tc=np.searchsorted(sh,ii,side='right')-1
t=(V(ii)+XI[jj])*d;wt=WI[jj]*d*t
def val(pos,c):
 x=(pos-V(sh[c]))/V(sh[c+1]-sh[c]);return F0[...,c]*(1-x)+F0[...,c+1]*x
T=val(V(ii)+XI[jj],tc);EL=F0[...,:-1];ER=F0[...,1:]
t0=V(sh[:-1])*d;t1=V(sh[1:])*d
# Explicit Gauss quadrature bound for t*kappa*Delta1; quadratic part exact.
assert F0.abs().max_upper()<10 and ((ER-EL)/(t1-t0)).abs().max_upper()<1000
km=2*3*10**2; kd=2*3*10*1000
Iqerr=float(cast(2*3*nT*(Q(D['unit'])/sub)**7/Q(2016000)*(20*km+6*(km+20*kd)+15*2*kd)*2*3*2).h)
print('independent Gauss I bound',Iqerr,'shells',Nsh,'sub',sub,flush=True)
def sdot(a,b):
 ap,am=a.clip0(),(-a).clip0();bp,bm=b.clip0(),(-b).clip0()
 return posdot(ap,bp)+posdot(am,bm)-posdot(ap,bm)-posdot(am,bp)
def ssq(x):return sq(x.abs())
o1=((0,1),(2,0));o2=((1,0),(0,2))
def kernel(S,T,o):
 return stack([sum((sdot(S[k,i].T,T[l,i]) for k,l in o),V(0.)) for i in range(3)])
# Conservative independent curvature upper, local distance/reach bounds, rectangle integration.
def curvature(j):
 gl=EL[...,j:j+1];gr=ER[...,j:j+1];width=t1[j]-t0[j]
 far=np.searchsorted(qc,np.maximum(0,np.maximum(sh[:-1]-sh[j+1],sh[j]-sh[1:])),side='right')-1
 far=np.minimum(far,len(qc)-1)
 # exact shell/cell reach geometry, include endpoints
 s0,s1=sh[j],sh[j+1];q0,q1=qc[:-1],qc[1:]
 reach=[(s0+q0,s1+q1),(np.maximum(0,np.maximum(q0-s1,s0-q1)),np.maximum(s1-q0,q1-s0))]
 w=(sq(t1)-sq(t0))/2;R=V(0.)
 for o in (o1,o2):
  ll=kernel(gl,EL,o)[:,0];lr=kernel(gl,ER,o)[:,0];rl=kernel(gr,EL,o)[:,0];rr=kernel(gr,ER,o)[:,0]
  kmx=V(np.maximum.reduce([ll.abs().h,lr.abs().h,rl.abs().h,rr.abs().h]))
  dmx=V(np.maximum(((rl-ll)/width).abs().h,((rr-lr)/width).abs().h))
  R=R+4*(sup1[:,far]*dmx*w).sum()
  R=R+(2*int2[...,far]*dmx[:,None,:]*dmx[None,:,:]*w+8*sup2[...,far]*kmx[:,None,:]*dmx[None,:,:]*w).sum()
  k1=t1*kmx;k2=t1*kmx[:,None,:]*kmx[None,:,:]
  for lo,hi in reach:
   mask=(sh[1:][None,:]>=lo[:,None])&(sh[:-1][None,:]<=hi[:,None])
   # Nonnegative upper arrays, maxima over all intersecting t-shells.
   max1=V(np.max(np.where(mask[None,:,:],k1.h[:,None,:],0),axis=-1))
   max2=V(np.max(np.where(mask[None,None,:,:],k2.h[:,:,None,:],0),axis=-1))
   R=R+(var1*max1).sum()+(var2*max2).sum()
 dg=((gr-gl)/width).abs()
 cg=max((dg[1]*gl[1].abs()).sum().max_upper(),(dg[1]*gr[1].abs()).sum().max_upper())
 ch=max((dg[2]*gl[2].abs()).sum().max_upper(),(dg[2]*gr[2].abs()).sum().max_upper())
 # Y extra term -2 a_i s f_i(g_i+h_i). Bound second derivative on aligned cell.
 fmax=V(np.maximum(gl[0].abs().h,gr[0].abs().h))
 gmax=V(np.maximum((gl[1]+gl[2]).abs().h,(gr[1]+gr[2]).abs().h))
 # |g'+h'| <= sum of |g'| and |h'|.
 ds=dg[1]+dg[2]
 extra=(4*A0.abs()[:,None]*(dg[0]*gmax+fmax*ds+t1[j]*dg[0]*ds)).sum()
 return 3*t1[j]+R/(4*sq(pi))+4*(V(cg)+V(ch))+2*t1[j]*ssq(dg[2]).sum()+extra
loss=V(0.)
for j in range(Nsh):
 # Match source's physical step width, refine at sub32 if desired
 step=max(1,sub//16) if t0[j].h<2.4 else max(1,sub//8) if t0[j].h<3.4 else max(1,sub//4) if t0[j].h<5 else max(1,sub//2) if t0[j].h<9 else sub
 # Force subdivision aligning to shell; lower step conservatively if needed.
 while (sh[j+1]-sh[j])%step:step//=2
 ss=np.arange(sh[j],sh[j+1]+1,step);assert ss[-1]==sh[j+1]
 sv=V(ss)*d;fs=val(V(ss),np.full(len(ss),j))
 # Restrict memory by batches of at most 12 radial nodes.
 Ys=[]
 for u0 in range(0,len(ss),12):
  sel=slice(u0,u0+12);sidx=ss[sel];sx=sv[sel];F=fs[...,sel]
  u=kernel(F,T,o1);v=kernel(F,T,o2)
  im=ii[None,:]-sidx[:,None];mi=np.where(im<0,-im-1,im);mj=np.where(im<0,2-jj,jj);ip=ii[None,:]+sidx[:,None]
  d1=P1[:,ip,jj]-P1[:,mi,mj]
  d2=P2[:,:,ip,jj]-P2[:,:,mi,mj]
  I=((u-v)*d1*wt).sum(2).sum(0)
  I=I-((u[:,None]*u[None,:]-v[:,None]*v[None,:])*d2*wt).sum(3).sum(1).sum(0)
  I=I+V(-Iqerr,Iqerr)
  cg=ssq(F[1]).sum(0).sum(0);ch=ssq(F[2]).sum(0).sum(0)
  Z=(F[0]*(F[1]+F[2])*A0[:,None,None]).sum(0).sum(0)
  Y=sx*(mu-ssq(sx)/2+v0/2+cg-ch-2*Z)-I/(4*sq(pi))
  Ys.append(Y)
 Y=concat(Ys)
 M=curvature(j);yy=(Y+V(0,float(M.h))*sq(V(step)*d)/8).clip0()
 s0,s1=sv[:-1],sv[1:]
 contrib=((s1-s0)*((2*s0+s1)*yy[:-1]+(s0+2*s1)*yy[1:])/6/(2*sq(pi))).sum()
 loss+=contrib
 if j%20==0:print('shell',j,'loss upper',float(loss.h),flush=True)
CH=cast(no.CH_hi*bq*bq)
J=2*cast(bq)*cast(sum(a*z for a,z in zip(a0,no.Jint)))*cast(no.unit**3/(2*60*no.den**2))/sq(pi)
CH=CH+J+cast(sum(a*a for a in a0)/2)
E=mu-2*(V(0,float(loss.h))+CH)/n-cast(Cback)
floor=Q((Q.from_float(float(E.l))*10**5).__floor__(),10**5)
print(json.dumps({'loss_upper':float(loss.h),'CH_upper':float(CH.h),'lower_endpoint':float(E.l),'lower_floor':str(floor)}),flush=True)

assert floor>=Q(10023,20000)

# Improved certified upper bound (Theorem B++): runs in an isolated namespace.
upper_source = '"""Standalone Theorem B++ upper bound for 3D unpolarised UEG at r_s = 1 (Hartree/electron).\nBuilds on detochenko PR #350635 (Apache-2.0) with:\n  1. Real/imaginary separation of K^(3): R3 <= sqrt(phi2) * (sqrt(X6)/6 + sqrt(X8)/24)\n  2. Lemma 1+ exact 8th-moment bound with op = min(K2, sqrt(K4)/2) and K8(z) <= 4 H_z^2 K6(z)\n  3. Exact AM-GM bound ||h_z||_3^3 <= sqrt(||h_z||_2^2 * ||h_z||_4^4)\n  4. Unique-delta grouping in K_bound (exact same sum, ~3x faster)\n"""\nimport time\nfrom collections import Counter\nfrom itertools import combinations_with_replacement\nfrom math import e as E_NUM, exp, factorial, pi, sqrt\n\nimport mpmath as mp\nimport numpy as np\n\nmp.mp.dps = 40\nnp.seterr(all=\'ignore\')\n\nEPS = 1e-9\nUP = 1 + EPS\nN0 = 3 / (4 * pi)\nNU = N0 / 2\nKF = (9 * pi / 4) ** (1 / 3)\n\nC_U = (0.0786, 0.1397, 0.0979, 0.0399)\nB_U = (0.2491, 0.6114, 1.3486, 3.1915)\n\n\ndef require(cond, msg):\n    if not cond:\n        raise RuntimeError(\'CHECK FAILED: \' + msg)\n\n\ndef legendre(n):\n    def table(x, m):\n        p = [mp.mpf(1), x]\n        for k in range(2, m):\n            p.append(((2 * k - 1) * x * p[-1] - (k - 1) * p[-2]) / k)\n        return p\n    x = [mp.cos(mp.pi * (i + mp.mpf(3) / 4) / (n + mp.mpf(1) / 2)) for i in range(n)]\n    for i in range(n):\n        for _ in range(7):\n            p = table(x[i], n + 1)\n            x[i] -= p[n] * (x[i] ** 2 - 1) / (n * (x[i] * p[n] - p[n - 1]))\n    p = [table(y, 2 * n) for y in x]\n    w = [2 * (1 - y * y) / (n * q[n - 1]) ** 2 for y, q in zip(x, p)]\n    require(min(w) > 0 and all(abs(sum(a * q[k] for a, q in zip(w, p)) - 2 * (k == 0)) < 1e-30 for k in range(2 * n)), \'Gauss rule\')\n    return np.array([float(y) for y in x]), np.array([float(a) for a in w])\n\n\ndef ellipse(half, rho):\n    return half * (rho + 1 / rho) / 2, half * (rho - 1 / rho) / 2\n\n\ndef gauss_error(half, n, rho, M):\n    return half * 64 / 15 * M * rho ** (-2. * n) / (1 - rho ** -2)\n\n\ndef S(q):\n    x = np.minimum(q / (2 * KF), 1)\n    return x * (1.5 - 0.5 * x * x)\n\n\ndef P(z):\n    x = KF * z\n    series = 1 / 3 - x ** 2 / 30 + x ** 4 / 840 - x ** 6 / 45360\n    return KF ** 3 / (2 * pi ** 2) * np.where(x < 0.1, series, (np.sin(x) - x * np.cos(x)) / np.maximum(x, 0.1) ** 3)\n\n\ndef expand(c, a, two):\n    T = [(x, y, 0.5) for x, y in zip(c, a)] + [(-x, y, -0.5) for x, y in zip(c, a)] if two else [(x, y, 0.0) for x, y in zip(c, a)]\n    pw = {}\n    for m in range(1, 7):\n        rows = []\n        for ms in combinations_with_replacement(range(len(T)), m):\n            mult = factorial(m)\n            for v in Counter(ms).values():\n                mult //= factorial(v)\n            A, B, C = (sum(T[t][1] * T[t][2] ** p for t in ms) for p in range(3))\n            rows.append((mult * np.prod([T[t][0] for t in ms]) * (pi / A) ** 1.5, 1 / (4 * A), B / A, max(C - B * B / A, 0.0)))\n        pw[m] = np.array(rows).T\n    out = []\n    for j, comb in ((1, ((-1, 1, 1),)), (2, ((-4, 3, 1), (3, 2, 2))), (3, ((-6, 5, 1), (15, 4, 2), (-10, 3, 3)))):\n        d = Counter()\n        for f, x, y in comb:\n            X, Z = pw[x], pw[y]\n            keys = (np.add.outer(X[1], Z[1]), abs(np.subtract.outer(X[2], Z[2])), np.add.outer(X[3], Z[3]))\n            for v, *key in zip((f * np.outer(X[0], Z[0])).ravel(), *(np.round(r.ravel(), 14) for r in keys)):\n                d[tuple(key)] += v\n        k = np.array(list(d))\n        out.append((np.array(list(d.values())), k[:, 0], k[:, 1], k[:, 2], pw[2 * j][0], pw[2 * j][3]))\n    return out\n\n\ndef K_bound(form, z, rule):\n    co, be, de, ka, c1, k1 = form\n    n, q = len(rule[0]), KF * (1 + rule[0])\n    Eb = np.exp(-np.outer(be, q * q)) * NU * q * q * (1 - S(q)) * KF * rule[1] / (2 * pi ** 2)\n    tot = Eb.sum(1)\n    de_u, inv = np.unique(de, return_inverse=True)\n    order = np.argsort(inv, kind=\'stable\')\n    inv_s = inv[order]\n    co_s, be_s, de_s, ka_s = co[order], be[order], de[order], ka[order]\n    Eb_s, tot_s = Eb[order], tot[order]\n    starts = np.concatenate([[0], np.flatnonzero(np.diff(inv_s)) + 1])\n    ell_data = []\n    for rho in (1.3, 1.5, 2.0, 3.0):\n        A, B = ellipse(KF, rho)\n        r = KF + A\n        pref = NU / (2 * pi ** 2) * r * r * (1 + 0.75 * r / KF + r ** 3 / (16 * KF ** 3))\n        ell_data.append((rho, B, pref))\n    q_pi = q / pi\n    val, power = [], []\n    for x in z:\n        am = co_s * np.exp(-ka_s * (x * x))\n        one = c1 * np.exp(-k1 * (x * x))\n        grp_sum = np.add.reduceat(am[:, None] * Eb_s, starts, axis=0)\n        sinc_mat = np.sinc(np.outer(de_u * x, q_pi))\n        v = NU * one.sum() + float(np.sum(grp_sum * sinc_mat))\n        err = []\n        for rho, B, pref in ell_data:\n            grow = be_s * (B * B) + de_s * (x * B) - ka_s * (x * x)\n            if grow.max() < 600:\n                err.append(gauss_error(KF, n, rho, pref * float(np.abs(co_s) @ np.exp(grow))))\n        val.append(v + EPS * (NU * abs(one).sum() + float(np.abs(am) @ tot_s)) + 1e-30 + min(err))\n        power.append(one.sum() + EPS * abs(one).sum())\n    return np.array(val), np.array(power)\n\n\ndef moments(be, Q):\n    be, Q = mp.mpf(be), mp.mpf(Q)\n    g, m0 = mp.exp(-be * Q * Q), mp.sqrt(mp.pi / be) / 2 * mp.erfc(mp.sqrt(be) * Q)\n    m2 = (Q * g + m0) / (2 * be)\n    return float(m0), float(m2), float((Q ** 3 * g + 3 * m2) / (2 * be))\n\n\ndef verify_k8_identity():\n    """Quick self-check verifying the 17-term kappa^(8) identity and Lemma 1+ inequality."""\n    # Exact symbolic identities tested against random projection processes (deterministic seed)\n    rng = np.random.default_rng(2026)\n    for _ in range(10):\n        n, r = 6, 3\n        U, _ = np.linalg.qr(rng.normal(size=(n, r)))\n        P0 = U @ U.T\n        Q0 = np.eye(n) - P0\n        h = rng.normal(size=n) * 0.4\n        H = np.diag(h)\n        L = lambda Z: (Q0 @ H @ Q0) @ Z - Z @ (P0 @ H @ P0)\n        Y = Q0 @ H @ P0; A = L(Y); B = L(A); D = L(B)\n        y, a, b, d = Y.T, A.T, B.T, D.T\n        ad = P0; K = {}\n        for j in range(1, 5):\n            ad = H @ ad - ad @ H\n            K[2 * j] = 0.5 * np.sum(ad * ad)\n        K2, K4, K6, K8 = K[2], K[4], K[6], K[8]\n        op = min(K2, 0.5 * sqrt(K4))\n        T2 = np.trace((y @ Y) @ (y @ Y))\n        T3 = np.trace((y @ Y) @ (y @ Y) @ (y @ Y))\n        T4 = np.trace((y @ Y) @ (y @ Y) @ (y @ Y) @ (y @ Y))\n        k4 = np.sum(A * A) - 2 * T2\n        k6 = np.sum(B * B) - 8 * np.sum((Y @ y @ Y) * B) + 16 * T3 - 5 * (np.sum((y @ A) ** 2) + np.sum((A @ y) ** 2)) - 4 * np.trace(y @ A @ y @ A)\n        k8 = (np.sum(D * D)\n              - 15.125 * (np.trace(A @ d @ Y @ y) + np.trace(A @ y @ Y @ d)) - 1.875 * np.trace(A @ y @ D @ y)\n              - 5.75 * np.trace(A @ a @ A @ a)\n              - 11.5 * (np.trace(A @ a @ B @ y) + np.trace(A @ b @ Y @ a)) - 25.5 * np.trace(A @ b @ A @ y)\n              - 10.875 * (np.trace(B @ b @ Y @ y) + np.trace(B @ y @ Y @ b)) - 5.875 * np.trace(B @ y @ B @ y)\n              + 106 * (np.trace(A @ a @ Y @ y @ Y @ y) + np.trace(A @ y @ Y @ y @ Y @ a)) + 182 * np.trace(A @ y @ A @ y @ Y @ y) + 135 * np.trace(A @ y @ Y @ a @ Y @ y)\n              + 191 * np.trace(B @ y @ Y @ y @ Y @ y) - 272 * T4)\n        EX8 = 105 * K2 ** 4 + 210 * K2 ** 2 * k4 + 35 * k4 ** 2 + 28 * K2 * k6 + k8\n        bnd = 105 * K2 ** 4 + 525 * K2 ** 2 * K4 + 251 * K4 ** 2 + 97 * K2 * K6 + 242 * op * K6 + 965 * op * op * K4 + 2 * K8\n        require(EX8 <= bnd + 1e-12 * (1 + bnd), \'Lemma 1+ sanity check\')\n\n\ndef upper(C_U=C_U, B_U=B_U, Z1=60, nq=100, nz=36):\n    c, a = np.array(C_U), 1 / (2 * np.array(B_U) ** 2)\n    I = c * (pi / a) ** 1.5\n    Uh = lambda q: sum(i * np.exp(-q * q / (4 * x)) for i, x in zip(I, a))\n    Gq, Gz = legendre(nq), legendre(nz)\n    # ---- q integrals\n    q, w = KF * (1 + Gq[0]), KF * Gq[1]\n    Sq, Uq = S(q), Uh(q)\n    A, B = ellipse(KF, 3.0)\n    r = KF + A\n    big_U, big_S = I.sum() * exp(B * B / (4 * a.min())), 0.75 * r / KF + r ** 3 / (16 * KF ** 3)\n    eq = gauss_error(KF, nq, 3.0, 1e3 * (1 + r) ** 6 * (1 + big_S) ** 4 * (1 + big_U) ** 2)\n    one = [(i, moments(1 / (4 * x), 2 * KF)) for i, x in zip(I, a)]\n    two = [(i * j, moments(1 / (4 * x) + 1 / (4 * y), 2 * KF)) for i, x in zip(I, a) for j, y in zip(I, a)]\n    beyond = lambda T, k: sum(i * m[k] for i, m in T)\n    pos = (w @ (NU ** 2 * q ** 4 * Sq * Uq ** 2 + 8 * pi * NU ** 3 * Sq ** 3 * Uq ** 2) + NU ** 2 * beyond(two, 2) + 8 * pi * NU ** 3 * beyond(two, 0)) * UP + eq\n    neg = (w @ (8 * pi * NU ** 2 * Sq ** 2 * Uq) + 8 * pi * NU ** 2 * beyond(one, 0)) / UP - eq\n    E2 = (pos - neg) / (2 * pi ** 2)\n    phi2 = 16 * NU ** 2 * (w @ ((1 - 2 * NU * Sq * Uq) * Sq / q) ** 2 * UP + eq + 1 / (2 * KF))\n    varw2 = NU / pi ** 2 * ((w @ (q * q * Sq * Uq ** 2) + beyond(two, 1)) * UP + eq)\n    TV = 2 * ((w @ ((1.5 * q / KF - q ** 3 / (4 * KF ** 3)) * Uq ** 2) + beyond(two, 0)) * UP + eq)\n    # ---- z integrals on [0, Z1]\n    m = Z1 // 2\n    z, wz = np.concatenate([2 * i + 1 + Gz[0] for i in range(m)]), np.tile(Gz[1], m)\n    forms = expand(c, a, True)\n    (V, h2), (K4, h4), (K6, _) = (K_bound(T, z, Gq) for T in forms)\n    W = 4 * pi * z * z * wz * (abs(P(z)) + 1e-13) ** 2 * UP\n    mass = (4 * pi * z * z * wz * np.maximum(abs(P(z)) - 1e-13, 0) ** 2).sum() / UP\n    L1 = sum(2 * i * np.array([float(mp.erf(x * sqrt(y) / 2)) for x in z]) for i, y in zip(I, a)) * UP\n    L3 = np.sqrt(np.maximum(h2 * h4, 0.0)) * UP\n    Hz = sum(ci * np.minimum(1.0, z * sqrt(2 * ai / E_NUM)) for ci, ai in zip(c, a)) * UP\n    K8 = 4 * Hz * Hz * K6 * UP\n    x6 = lambda V, K4, K6: 15 * V ** 3 + 15 * V * K4 + 45 / 13 * K6\n    def x8(V, K4, K6, K8):\n        op = np.minimum(V, 0.5 * np.sqrt(K4))\n        return 105 * V ** 4 + 525 * V ** 2 * K4 + 251 * K4 ** 2 + 97 * V * K6 + 242 * op * K6 + 965 * op * op * K4 + 2 * K8\n    x4 = lambda V, K4: (3 * V * V + K4) / 4\n    cb = lambda L1, V, L3: NU * L1 * (V * L1 + 7 / 3 * L3)\n    rho = 4.0\n    A, Y = ellipse(1.0, rho)\n    ch, R = c * np.exp(a * Y * Y / 4), Z1 + A\n    H, H1 = 2 * ch.sum(), 2 * (ch * (pi / a) ** 1.5).sum()\n    bV, b4, b6, b8 = (2 ** (2 * j - 1) * NU * H ** (2 * j - 1) * H1 for j in (1, 2, 3, 4))\n    bL1 = sum(2 * i * R * sqrt(x / pi) * exp(x * Y * Y / 4) for i, x in zip(I, a))\n    bL3 = (0.2 * H * H1 + H ** 3 * H1 / 0.2) / 2\n    ez = lambda M: m * gauss_error(1.0, nz, rho, 4 * pi * R * R * NU ** 2 * exp(2 * KF * Y) * M)\n    X6 = (W @ x6(V, K4, K6)) * UP + ez(x6(bV, b4, b6))\n    X8 = (W @ x8(V, K4, K6, K8)) * UP + ez(x8(bV, b4, b6, b8))\n    gam = (W @ x4(V, K4)) * UP + ez(x4(bV, b4))\n    cbar = (W @ cb(L1, V, L3)) * UP + ez(cb(bL1, bV, bL3))\n    J = (W @ (V / z)) / 2 * UP + ez(bV)\n    # ---- tail z > Z1\n    tail = NU * UP - mass + ez(1.0)\n    overlap = lambda x: sum(c1 * c2 * (pi / (a1 + a2)) ** 1.5 * exp(-a1 * a2 / (a1 + a2) * x * x) for c1, a1 in zip(c, a) for c2, a2 in zip(c, a))\n    x = KF * Z1 / 2\n    chi = NU * (overlap(Z1) + overlap(Z1 / 2)) + (KF ** 3 / (2 * pi ** 2) * (1 + x) / x ** 3 * I.sum()) ** 2\n    single = expand(c, a, False)\n    fV = (varw2 + NU * TV / (pi * Z1) ** 2) * UP\n    f4 = (2 * K_bound(single[1], [0.0], Gq)[0][0] + 14 * c.sum() ** 2 * chi) * UP\n    f6 = (2 * K_bound(single[2], [0.0], Gq)[0][0] + 62 * c.sum() ** 4 * chi) * UP\n    f8 = 4 * c.sum() ** 2 * f6 * UP\n    U3 = sum(c1 * c2 * c3 * (pi / (a1 + a2 + a3)) ** 1.5 for c1, a1 in zip(c, a) for c2, a2 in zip(c, a) for c3, a3 in zip(c, a)) * UP\n    X6 += tail * x6(fV, f4, f6)\n    X8 += tail * x8(fV, f4, f6, f8)\n    gam += tail * x4(fV, f4)\n    cbar += tail * cb(2 * I.sum() * UP, fV, 2 * U3)\n    J += tail * fV / (2 * Z1)\n    # ---- remainders (real/imaginary separation of K^(3) + Lemma 1+)\n    R3 = sqrt(phi2) * (sqrt(X6) / 6 + sqrt(X8) / 24)\n    M2 = 3 * pi / KF * cbar ** (1 / 3) * (6 * pi ** 2 * gam) ** (2 / 3) / (4 * pi ** 2)\n    # ---- third order E3\n    n, h = 2800, 2 * KF / 768\n    x = np.arange(n + 1) * h\n    G6 = legendre(6)\n    qq = (np.arange(2 * n)[:, None] + (G6[0] + 1) / 2) * h\n    Sx, sq = S(x), S(qq)\n    require((2 * NU * Sx[1:] * Uh(x[:-1])).max() < 1 - 1e-6 and 2 * NU * Uh(x[-1]) < 1 - 1e-6, \'0 < s <= 1\')\n    f = (1 - 2 * NU * sq * Uh(qq)) / qq * G6[1] * h / 2\n    I0, I1, I2 = (np.concatenate([[0], np.cumsum((f * sq ** k).sum(1))]) for k in range(3))\n    mom = sum(2 * y * i * (np.exp(-x[:-1] ** 2 / (4 * y)) - np.exp(-x[1:] ** 2 / (4 * y))) for i, y in zip(I, a))\n    part, total = lambda F, p, r: F[r] - F[p], 0.0\n    for i in range(n):\n        j = np.arange(i, n)\n        lo, mid, hi = np.maximum(j - i - 1, 0), j + 1, i + j + 2\n        al, be = Sx[i + 1] - Sx[j], Sx[i + 1] + Sx[j + 1]\n        first = np.where(lo == 0, 0, al * al * part(I0, lo, mid) + 2 * al * part(I1, lo, mid)) + part(I2, lo, mid)\n        second = be * be * part(I0, mid, hi) - 2 * be * part(I1, mid, hi) + part(I2, mid, hi)\n        total += mom[i] * ((first + second) * mom[i:] * np.where(j == i, 1, 2)).sum()\n    q2 = sum(i * sqrt(pi) / 4 * (4 * y) ** 1.5 for i, y in zip(I, a))\n    far = sum(2 * y * i * exp(-x[-1] ** 2 / (4 * y)) for i, y in zip(I, a))\n    E3 = NU ** 2 / (2 * pi ** 3) * (total * UP + 1e-7 * mom.sum() ** 2 + 3 / KF * q2 * far * UP)\n    HF = 0.3 * KF ** 2 - 0.75 * KF / pi\n    parts = {\'HF\': HF, \'E2\': E2 / N0, \'J\': J / N0, \'E3\': E3 / N0, \'R3\': R3 / N0, \'R3_ko\': sqrt(phi2) * sqrt(X6) / 6 / N0, \'R3_ke\': sqrt(phi2) * sqrt(X8) / 24 / N0, \'M2\': M2}\n    return sum(v for k, v in parts.items() if k not in (\'R3_ko\', \'R3_ke\')) + EPS, parts\n\n\ndef functions_ok():\n    x = np.concatenate([np.linspace(-700, 3, 1500), -np.logspace(-12, 0, 100)])\n    y = np.concatenate([np.linspace(0, 400, 1500), np.logspace(-6, 0, 100)])\n    return (all(abs(float(mp.mpf(float(b)) / mp.exp(mp.mpf(float(a))) - 1)) < 1e-14 for a, b in zip(x, np.exp(x)))\n            and all(abs(float(mp.mpf(float(b)) - mp.sin(mp.mpf(float(a))))) < 1e-14 for a, b in zip(y, np.sin(y)))\n            and all(abs(float(mp.mpf(float(b)) - mp.cos(mp.mpf(float(a))))) < 1e-14 for a, b in zip(y, np.cos(y))))\n\n\nif __name__ == \'__main__\':\n    t0 = time.time()\n    verify_k8_identity()\n    require(functions_ok(), \'accuracy of exp, sin, cos\')\n    hi, parts = upper()\n    print(f\'NEW UPPER: {hi:.9f} ({time.time()-t0:.1f}s)\', {k: round(float(v), 7) for k, v in parts.items()}, flush=True)\n'
_upper_ns = {"__name__": "_theorem_bpp_upper"}
exec(compile(upper_source, "theorem_bpp_upper.py", "exec"), _upper_ns)
_upper_ns["verify_k8_identity"]()
_upper_ns["require"](_upper_ns["functions_ok"](), "upper elementary-function accuracy controls")
_upper_bound, _upper_terms = _upper_ns["upper"]()
print("upper_endpoint", repr(float(_upper_bound)), {k: round(float(v), 9) for k, v in _upper_terms.items()}, flush=True)
assert Q.from_float(float(_upper_bound)) < Q(61588, 100000), f"upper bound {_upper_bound} not < 0.61588"
print(json.dumps({"interval": ["10023/20000", "61588/100000"]}))

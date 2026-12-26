# Adapted from #376865 / #344104 (deronekokitakami-sudo), #344753 (FMP-engineer), #329941 (SamPetkov), and #300677 (treybeathard-jpg), Apache-2.0.
"""Certified enclosure of the spectral gap of the spin-2 AKLT model on the square lattice. UPPER END (from our #344104, same parameters, faster arithmetic: README section V; code in section "UPPER END"): trial vectors (1 - t H) Phi - sum_p D_p with Phi the staggered single mode and local dressings D_p on a checkerboard of plaquettes; only the structure factor is long-ranged, and it is bounded from below by finitely many short-range correlations with the help of reflection positivity and of a decay bound (README 2d); exact integer enclosures over the pairing coefficients of the exterior of a 3 x 3 and a 2 x 4 block; translation equalities between places of the blocks (README 2c). LOWER END (section "LOWER END"): the recursion of pull request #329941 by Samuil Petkov (Apache-2.0), which builds on #300677 (treybeathard-jpg, Apache-2.0) and Aronow & Lopatto, recomputed here, with these changes (README sections with the same letters): P the 8-site, 5-site and ring patches (heights H < 12, seam) with tighter values, same exact positive-definiteness tests; S star gap s >= 23619/500000 (the value of #344753, FMP-engineer-1), certified here by exact elimination; R exponents rounded up to 1/10^4 instead of 1/100; R_MIN = 50 (#329941: 52);"""
import os
# One BLAS thread: the sandbox has one core, and a pool of threads only competes for it. This changes the speed, not the arithmetic.
for _name in("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
 os.environ[_name]="1"
# LOWER END: [README sections M, README sections G, README sections Q, README section TB, README sections RC]
import gc
import json
import math
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations,pairwise,product
from math import ceil,comb,factorial,floor,gcd,isqrt,lcm,prod
from types import SimpleNamespace
import numpy as np
def check(cond,msg=""):
 """Fail-closed runtime verification gate (never bypassed by -O)."""
 if not cond:
  raise RuntimeError(f"Certification check failed: {msg}")
  # 1. Exact rational series helpers & elementary bounds
E_UP=F(2718282,10**6)  # verified e < E_UP below
def series_lo(x,n=28):
 """Strict lower bound on exp(x) for x >= 0 via truncated Taylor series."""
 x=F(x)
 check(x>=0,"series_lo requires x >= 0")
 return sum(x**j/factorial(j)for j in range(n+1))
def series_hi(x,n=20):
 """Strict upper bound on exp(x) for 0 <= x < 1 via Taylor series + geometric tail."""
 x=F(x)
 check(0<=x<1,"series_hi requires 0 <= x < 1")
 return sum(x**j/factorial(j)for j in range(n+1))+F(n+2,(n+1)*factorial(n+1))*(x**(n+1))
def mean_bound(a,b,c):
 """Exact aligned three-factor mean-norm upper bound m(a, b, c)."""
 a,b,c=map(F,(a,b,c))
 return((a+b+c)/3+a*b*c/5)/(1+(a*b+b*c+c*a)/3)
def certify_log_ratio(hi,lo,digits=10000):
 """Certify a rational upper bound r on log(hi / lo) via hi < lo * series_lo(r)."""
 hi,lo=F(hi),F(lo)
 check(hi>=lo>0,"certify_log_ratio domain")
 if hi==lo:
  return F(0)
 est=ceil(math.log(float(hi/lo))*digits)
 for k in range(est,est+20):
  r=F(k,digits)
  if hi<lo*series_lo(r,28):
   return r
 raise RuntimeError(f"Failed to certify log({hi}/{lo})")
 # 2. Five-spin quantum star spectral gap (exact Bareiss PSD on Sz = 0)
def bareiss_psd(m):
 """Exact integer Bareiss elimination certifying positive semidefiniteness."""
 a=m.tolist()
 last,rank=1,0
 for i,row in enumerate(a):
  b=row[i]
  check(b>=0,f"Bareiss negative pivot {b} at row {i}")
  if b==0:
   check(not any(row[i:]),f"Bareiss zero pivot with nonzero row {i}")
   continue
  rank+=1
  for j in range(i+1,len(a)):
   r=a[j]
   off=row[j]
   for k in range(j,len(a)):
    u,v=divmod(b*r[k]-off*row[k],last)
    check(v==0,"Bareiss non-exact integer division")
    r[k]=u
  last=b
 return rank
S_STAR=F(23619,500000)  # NEW STAR: star gap lower bound; value of #344753, certified by star() below
def star():
 """Certify 5-spin star spectral gap s >= S_STAR on the 381-dim Sz = 0 subspace (NEW STAR: B^2 test as in #308146 / #344753)."""
 states=[t for t in product(range(5),repeat=5)if sum(t)==10]
 ind={s:i for i,s in enumerate(states)}
 n=len(states)
 check(n==381,"star state count")
 a=np.ones(n,dtype=np.int64)
 B=np.zeros((n,n),dtype=np.int64)
 for i,s in enumerate(states):
  for r in s:
   a[i]*=comb(4,r)
  for j in range(1,5):
   k=s[0]+s[j]
   v,rem=divmod(280*comb(4,s[0])*comb(4,s[j]),comb(8,k))
   check(rem==0,"star matrix divisibility")
   for d in range(max(0,k-4),min(4,k)+1):
    t=list(s)
    t[0],t[j]=d,k-d
    B[ind[tuple(t)],i]+=v
 check(int(B.min())>=0 and bool((B.sum(axis=1)==1120).all()),"star B bounds")
 check(bool((a[:,None]*B==a*B.T).all()),"star detailed balance")
 # B = 280 H_star (in the weighted basis). 62500 B^2 - 826665 B >= 0 means: every eigenvalue of B is 0 or >= 826665/62500, i.e. every positive eigenvalue of H_star is >= 826665/(62500 * 280) = S_STAR.
 S_DEN,S_NUM=62500,826665
 check(F(S_NUM,S_DEN*280)==S_STAR,"star constant")
 # |B @ B| <= 1120^2 (B >= 0, row sums 1120), a <= 6^5, sector rows have L1 norm <= 4 (checked below): all int64 sums are exact.
 check((S_DEN*1120**2+S_NUM*1120)*(6**5)*16<(1<<63),"star int64 range")
 mat=a[:,None]*(S_DEN*(B@B)-S_NUM*B)
 check(bool((mat.T==mat).all()),"star symmetry")
 sw1=np.array([ind[x,z,y,t,w]for x,y,z,t,w in states])
 sw2=np.array([ind[x,y,z,w,t]for x,y,z,t,w in states])
 for p in(sw1,sw2):
  check(bool((mat[p][:,p]==mat).all()),"star C2xC2 invariance")
 total,rank=0,0
 for s_ch,t_ch in product((-1,1),repeat=2):
  rows=[]
  for i in range(n):
   ids=[i,sw1[i],sw2[i],sw2[sw1[i]]]
   if min(ids)!=i:
    continue
   v=np.zeros(n,dtype=np.int64)
   for j,w in zip(ids,(1,s_ch,t_ch,s_ch*t_ch)):
    v[j]+=w
   if v.any():
    rows.append(v)
  L=np.asarray(rows,dtype=np.int64)
  # Entry magnitude check before sector matmul:
  check(int(np.abs(L).sum(axis=1).max())<=4,"star char row L1")
  sub=L@mat@L.T
  check(bool((sub==sub.T).all()),"star sector symmetry")
  r=bareiss_psd(sub)
  total+=len(L)
  rank+=r
 check(total==381 and rank==337,f"star total={total}, rank={rank}")
 print(f"star certified: s >= {S_STAR}, dim=381, rank=337",flush=True)
 # 3. Exact sphere integration & certified PSD tests (int64 + 40-bit split-BLAS)
CONJ=(0,1,3,2)
DENOM=(1,1,2,2)
def peak(x):
 return max(int(x.max()),-int(x.min()))
@lru_cache(None)
def sphere(status,z,u,v):
 if u!=v or z%2:
  return F(0)
 if z==u==0:
  return F(1)
 check(status in(1,2)and z+u+v<=4,"sphere moment domain")
 return(1 if status==1 else F(3,5))*sum(F((-1)**i*comb(u,i),z+2*i+1)for i in range(u+1))
def chain(A,B):
 check(A.shape[-1]==B.shape[-2],"chain shape")
 check(peak(A)*peak(B)*A.shape[-1]<(1<<63),"chain int64 overflow")
 return(A[:,None]@B[None,:]).reshape(-1,A.shape[-2],B.shape[-1])
def positive_30(matrix):
 """Exact int64 Gershgorin PD certificate on symmetric int64 matrix (30-bit rounded)."""
 d=len(matrix)
 check(matrix.shape==(d,d)and bool((matrix==matrix.T).all()),"pos30 sym")
 h=peak(matrix)
 check(h>0,"pos30 nonzero")
 scale=h//(1<<30)+1
 q,r=np.divmod(matrix,scale)
 a=(q+(2*r>scale)).astype(np.int64)
 check(peak(a)<=(1<<30),"pos30 a bound")
 if d==1:
  check(int(matrix[0,0])>0,"pos30 dim1")
  return True
 mat=matrix.astype(np.float64)/h
 try:
  trial=np.linalg.inv(np.linalg.cholesky(mat)).T
 except np.linalg.LinAlgError:
  return False
 if not np.isfinite(trial).all():
  return False
 t=np.rint(trial*(56000.0/np.abs(trial).sum(axis=0).max())).astype(np.int64)
 check(int(t.min())>=-60000 and int(t.max())<=60000,"pos30 t range")
 norms=np.abs(t).sum(axis=0)
 check(int(norms.max())<=60000,"pos30 t norm")
 check(60000**2*(1<<30)<(1<<63),"pos30 int64 matmul")
 g=t.T@(a@t)
 check(bool((g==g.T).all()),"pos30 g sym")
 allnorms=int(norms.sum())
 for i,row in enumerate(g.tolist()):
  margin=2*row[i]-sum(map(abs,row))
  cost=int(norms[i])*allnorms
  if 2*margin<=cost:
   return False
 return True
 # 4. Local (H1) verification (7,962 templates; NEW: a threshold for each class of README DW2)
def mirror(pattern):
 exit_id,status,ring,tip=pattern
 return((4-exit_id)%8,tuple(status[(4-i)%8]for i in range(8)),tuple(ring[(3-i)%8]for i in range(8)),tuple(tip[(4-i)%8]for i in range(8)),)
def patterns():
 possible=(0,1,2,4,7)
 answer=set()
 for east,north,west,south in product(possible,possible,possible,(0,3,5,6)):
  live=[east,0,north,0,west,0,south,0]
  tip=tuple(int(bool(r&4))for r in live)
  fixed=[0 if r==0 else 1 if r==7 else 2 for r in live]
  choices=[]
  for i in(1,3,5,7):
   a,b=live[i-1],live[(i+1)%8]
   pair=(int(bool(a&2)),int(bool(b&1)))
   opts=[(0,0,0)]
   if any(pair):
    opts.append((2,*pair))
    if(not a or pair[0])and(not b or pair[1]):
     opts.append((1,*pair))
   choices.append(opts)
  for decisions in product(*choices):
   kinds=fixed[::]
   links=[0]*8
   for i,(s,a,b)in zip((1,3,5,7),decisions):
    kinds[i]=s
    links[i-1],links[i]=a,b
   if not(links[5]or links[6]or tip[6]):
    kinds[6]=0
   for j in(0,2,4):
    if kinds[j]:
     rec=(j,tuple(kinds),tuple(links),tip)
     answer.add(min(rec,mirror(rec)))
 check(len(answer)==7962 and sum(p[0]==2 for p in answer)==2696,"H1 pattern count")
 return sorted(answer)
def incoming(status,left,right,center,external,amp):
 prodlist=[[(0,F(1)),(1,(1-2*a)*amp)]if a==b else[(2 if a else 3,amp)]for a,b in external]
 result=F(0)
 for terms in product(*prodlist):
  d=[CONJ[left],right,center]
  val=F(1,DENOM[left])
  for x,weight in terms:
   d.append(x)
   val*=weight
  result+=val*sphere(status,d.count(1),d.count(2),d.count(3))
 return result
def terminal_site(status,left,right,a,b,sign):
 r=sign*F(1,2 if status==1 else 3)
 if left==right==0:
  return F(int(a==b))
 d=CONJ[left]if left else right
 if d==1:
  return(1-2*a)*r*int(a==b)
 return 2*r*int((a,b)==((0,1)if d==2 else(1,0)))/DENOM[left]
@lru_cache(None)
def factor(status,dl,dr,axial,center,tip,sign,reduce):
 leaf=bool(status and not axial and dl+dr==1 and reduce)
 count=tip if axial else(1 if leaf else 2)if status else 0
 basis=list(product((0,1),repeat=count))
 if count==2 and status==1:
  basis.remove((1,0))
 dim=len(basis)
 vals=[]
 for h in range(4 if center else 1):
  for a,b in product(basis,repeat=2):
   for l,r in product(range(1+3*dl),range(1+3*dr)):
    if leaf:
     val=terminal_site(status,l,r,a[0],b[0],sign)
    else:
     amp=sign*(F(3,5)if tip else 1)
     val=incoming(status,l,r,h,zip(a,b),amp)
    vals.append(val)
 scale=lcm(*(v.denominator for v in vals))
 scaled=[scale*x for x in vals]
 check(all(v.denominator==1 and abs(v)<=200 for v in scaled),"factor int range")
 arr=np.array([int(v)for v in scaled],dtype=np.int64)
 return(tuple(sum(a)for a in basis),count,arr.reshape((-1,dim*dim,1+3*dl,1+3*dr)))
@lru_cache(None)
def block_indices(rows,split_k=4):
 dims=[len(x)for x in rows]
 n=sum(max(x)for x in rows)
 reps=[z for z in product(*[range(d)for d in dims])if sum(row[i]for row,i in zip(rows,z))==n//2]
 t=np.array(reps,dtype=np.int32).T
 def encode(lo,hi):
  code=np.zeros((len(reps),len(reps)),np.int32)
  cap=1
  for k in range(lo,hi):
   code=code*(dims[k]**2)+t[k,:,None]*dims[k]+t[k,None,:]
   cap*=dims[k]**2
  check(cap<(1<<31),"block_indices int32 range")
  return code.ravel()
 return encode(0,split_k),encode(split_k,len(rows)),len(reps)
H1_CLASS=((961,1000),(981,1000),(1983,2000),(935,1000),(942,1000),(963,1000),(958,1000))  # A/B >= p/q, README DW8
def h1_class(pat):
 """Class of README DW2 of a ring pattern. Ring positions 0..7 counterclockwise, 6 = where the trail came from, exits 0, 2, 4; a pair (axial, corner, axial) is free iff the three sites have status 0 (all bonds present:"""
 out,kind,link,_=pat
 right=kind[0]==kind[1]==kind[2]==1 and link[0]==link[1]==1
 left=kind[2]==kind[3]==kind[4]==1 and link[2]==link[3]==1
 n=right+left
 if out==2:
  return n
 return 3 if n==0 else 6 if n==2 else 5 if(right if out==0 else left)else 4
def integral(pat,inversions,reduce):
 out,status,links,tips=pat
 pieces=[factor(a,links[i-1],links[i],i%2==0,bool(a and i in(0,2,4)),tips[i],-1 if(inversions>>i)&1 else 1,reduce,)for i,a in enumerate(status)]
 check(sum(item[1]for item in pieces)<=11,"H1 qubit cap")
 ix,iy,d=block_indices(tuple(item[0]for item in pieces),4)
 t=[item[2]for item in pieces]
 pp,qq=H1_CLASS[h1_class(pat)]
 terms=[((0,0,0),30*(qq-pp))]
 for i,j in((0,2),(0,4),(2,4)):
  if not(status[i]and status[j]):
   continue
  wt=5*qq-(0 if out in(i,j)else 3*pp)
  for c in(1,2,3):
   h=[0,0,0]
   h[i//2],h[j//2]=c,CONJ[c]
   terms.append((tuple(h),wt*(2//DENOM[c])))
 pairs=[[chain(m,t[i+1][0])for m in t[i]]for i in range(0,8,2)]
 ls,upper={},{}
 for(a,b,c),w in terms:
  left=chain(pairs[0][a],pairs[1][b])
  upper[c]=upper.get(c,0)+peak(left)*w
  check(upper[c]<(1<<63),"H1 left sum int64")
  ls[c]=left*w if c not in ls else ls[c]+left*w
 parts,mag=[],0
 for c,m in ls.items():
  right=chain(pairs[2][c],pairs[3][0])
  left=m.reshape(len(m),-1)
  right=right.transpose(0,2,1).reshape(len(right),-1)
  check(left.shape[1]==right.shape[1],"H1 join dim")
  mag+=peak(left)*peak(right)*left.shape[1]
  parts.append((left,right))
 check(mag<(1<<63),"H1 total mag int64")
 result=np.zeros((d*d,),dtype=np.int64)
 for left,right in parts:
  for k in range(0,len(ix),32768):
   sl=slice(k,k+32768)
   result[sl]+=(left[ix[sl]]*right[iy[sl]]).sum(axis=1)
 result=result.reshape(d,d)
 check(bool((result==result.T).all()),"H1 sym")
 return result
def ring_check():
 choices=(15,60,4,17,14,12,6,19,49,51,56)
 pats=patterns()
 for k,pat in enumerate(pats):
  for reduce,mask in product((True,False),choices):
   if positive_30(integral(pat,mask,reduce)):
    break
  else:
   raise RuntimeError(f"H1 local inequality failed on pattern {k}: {pat}")
 factor.cache_clear()
 block_indices.cache_clear()
 gc.collect()
 count=[sum(h1_class(p)==c for p in pats)for c in range(7)]
 check(min(count)>0,"H1 classes")
 print("H1 local rings certified:",len(pats),"per class",count,"thresholds",H1_CLASS,flush=True)
 # 5. Local bridge-deletion patches (spin patches, 8-site, 5-site, 4-neighbor ring)
def site_value(a,b,arcs,scale):
 alts=[[(0,F(1)),(1,(1-2*i)*r)]if i==j else[(2 if i else 3,r)]for i,j,r in zip(a,b,scale)]
 w=F(0)
 for terms in product(*alts):
  t=list(arcs)
  val=F(1)
  for z,r in terms:
   t.append(z)
   val*=r
  w+=val*sphere(1,t.count(1),t.count(2),t.count(3))
 return w
@lru_cache(None)
def site_tensor_ud(t,left,right,up,down,mark):
 """Exact integer site tensor with separate up/down axes and singlet drop on (1, 1) corners."""
 basis=list(product((0,1),repeat=len(t)))
 if len(t)==2 and t[0]==t[1]and abs(t[0])==1:
  basis.remove((1,0))
 shape=(len(basis)**2,4**left,4**right,4**up,4**down,4**mark)
 vals=[]
 for a,b in product(basis,repeat=2):
  for l,r,u_i,d_i,h in product(*(range(z)for z in shape[1:])):
   v=site_value(a,b,(CONJ[l],r,u_i,CONJ[d_i],h),t)
   vals.append(v/(DENOM[l]*DENOM[d_i]))
 D=lcm(*(v.denominator for v in vals))
 scaled=[v*D for v in vals]
 check(all(x.denominator==1 and abs(x)<1000000 for x in scaled),"site_tensor range")
 arr=np.array([int(x)for x in scaled],dtype=np.int64).reshape(shape)
 g=int(np.gcd.reduce(arr.ravel()))
 if g>1:
  arr//=g
 return tuple(sum(a)for a in basis),arr
# ---- NEW SPIN PATCH (README section Q): 5-column patches with the rows below the deleted site, tested per total spin J. ----
def _irreps(dims):
 """Site spaces of dimension 2 (spin 1/2) or 3 (two equal unit legs: coordinates (v00, v01 + v10, v11), spin 1)."""
 n=1
 for d in dims:
  n*=d
 lower=np.zeros((n,n),dtype=np.int64)  # S^- : 0 -> 1 -> 2 ; spin 1 coordinates: S^- e0 = 2 e1, S^- e1 = e2, S^+ e1 = e0, S^+ e2 = 2 e1
 raise_=np.zeros((n,n),dtype=np.int64)
 w=np.zeros(n,dtype=np.int64)
 states=list(product(*[range(d)for d in dims]))
 pos={s:i for i,s in enumerate(states)}
 for s,i in pos.items():
  w[i]=sum(d-1-2*k for d,k in zip(dims,s))  # 2 S_z
  for q,d in enumerate(dims):
   if s[q]+1<d:
    t=s[:q]+(s[q]+1,)+s[q+1:]
    lower[pos[t],i]+=2 if(d==3 and s[q]==0)else 1
    raise_[i,pos[t]]+=2 if(d==3 and s[q]==1)else 1
 nrm=np.array([0.5**sum(d==3 and k==1 for d,k in zip(dims,s))for s in states])
 out={}
 for tj in range(int(w.max()),-1,-2):
  cols=[int(i)for i in np.flatnonzero(w==tj)]
  rows=[int(i)for i in np.flatnonzero(w==tj+2)]
  A=[[F(int(raise_[r,c]))for c in cols]for r in rows]
  piv,r=[],0
  for c in range(len(cols)):  # reduced row echelon form
   k=next((i for i in range(r,len(A))if A[i][c]!=0),None)
   if k is None:
    continue
   A[r],A[k]=A[k],A[r]
   z=A[r][c]
   A[r]=[x/z for x in A[r]]
   for i in range(len(A)):
    if i!=r and A[i][c]!=0:
     f=A[i][c]
     A[i]=[x-f*y for x,y in zip(A[i],A[r])]
   piv.append(c)
   r+=1
  check(r==len(rows),"irreps: S^+ is onto")
  free=[c for c in range(len(cols))if c not in piv]
  if not free:
   continue
  H=np.zeros((n,len(free)),dtype=np.int64)
  for a,c in enumerate(free):
   v={c:F(1)}
   for i,p in enumerate(piv):
    if A[i][c]!=0:
     v[p]=-A[i][c]
   den=lcm(*(z.denominator for z in v.values()))
   for p,z in v.items():
    H[cols[p],a]=int(z*den)
  # better conditioned basis: H T with an integer upper triangular T, nonzero diagonal (a float proposal; norm of the coordinate v01 + v10: 1/2)
  g=(H*nrm[:,None]).T@H
  T=np.linalg.inv(np.linalg.cholesky(g)).T
  T=np.triu(np.rint(16*T/np.abs(T).max(axis=0))).astype(np.int64)
  check(bool(np.diag(T).all()),"irreps: T is invertible")
  H=H@T
  H=H//np.gcd.reduce(H,axis=0)
  check(not(raise_@H).any(),"irreps: highest weight")
  tower={tj:H}
  for tm in range(tj-2,-tj-1,-2):
   H,k=lower@H,(tj-tm)//2
   check(not(H%k).any(),"irreps: divided power")
   H=H//k
   tower[tm]=H
  check(not(lower@H).any(),"irreps: tower ends")
  out[tj]=tower
 check(sum((tj+1)*t[tj].shape[1]for tj,t in out.items())==n,"irreps: dimension")
 return out
def _coupling(ta,tb,tJ):
 """Integers c_m (key 2m) with sum_m c_m |ja, m>|jb, J - m> of highest weight J, and lam = <Psi|u>/<Psi|Psi> for u = |ja, ja>|jb, J - ja> (|j, m> = (S^-)^(j-m) / (j-m)! |j, j>:"""
 ms=[tm for tm in range(ta,-ta-1,-2)if abs(tJ-tm)<=tb]
 check(ms[0]==ta,"coupling: m = ja occurs")
 c={ta:F(1)}
 for tm in ms[1:]:  # c_m (ja + m + 1) + c_{m+1} (jb + J - m) = 0
  c[tm]=-c[tm+2]*F(tb+tJ-tm,ta+tm+2)
 den=lcm(*(z.denominator for z in c.values()))
 c={k:int(z*den)for k,z in c.items()}
 def nrm(tj,tm):
  return comb(tj,(tj-tm)//2)
 lam=F(c[ta]*nrm(ta,ta)*nrm(tb,tJ-ta),sum(z*z*nrm(ta,k)*nrm(tb,tJ-k)for k,z in c.items()))
 return c,lam
def _itensordot(T,t,ax,bx):
 """Exact int64 tensordot; T is split into parts of 24 bits and every float64 sum stays below 2^53."""
 n=prod(T.shape[i]for i in ax)
 check(peak(t)*n*(1<<24)<(1<<53)and peak(T)*peak(t)*n<(1<<62),"tensordot range")
 out,tf=0,t.astype(np.float64)
 for k,x in enumerate(_limbs(T,24)):
  out=out+(np.rint(np.tensordot(x,tf,axes=(ax,bx))).astype(np.int64)<<(24*k))
 return out
def _site_network(sites):
 """Contract site tensors. sites: list of (legs, x, y, bonds) with bonds a subset of "lrudh" (h = mark of the bond to the deleted site)."""
 T,lab,dims=np.ones((),dtype=np.int64),[],[]
 for legs,x,y,bonds in sites:
  sp,t=site_tensor_ud(legs,*(int(b in bonds)for b in "lrudh"))
  name={"l":("H",x,y),"r":("H",x+1,y),"u":("V",x,y+1),"d":("V",x,y),"h":("M",x,y)}
  keep=[b for b in "lrudh" if b in bonds]
  n=len(sp)
  t=t.reshape((n,n)+(4,)*len(keep))
  tl=[("a",x,y),("b",x,y)]+[name[b]for b in keep]
  dims.append(((x,y),n))
  shared=[z for z in lab if z in tl]
  T=_itensordot(T,t,[lab.index(z)for z in shared],[tl.index(z)for z in shared])
  lab=[z for z in lab if z not in shared]+[z for z in tl if z not in shared]
  T=T//int(np.gcd.reduce(T.ravel()))
 st=[z for z in lab if z[0]=="a"]
 op=sorted(z for z in lab if z[0]in "HVM")
 perm=[lab.index(z)for z in st]+[lab.index(("b",)+z[1:])for z in st]+[lab.index(z)for z in op]
 T=T.transpose(perm)
 n=prod(d for _,d in dims)
 return[d for _,d in dims if d>1],T.reshape((n,n)+(4,)*len(op)),op
def _patch_parts(lo,hi,s_low,tops,sides,flip,all_parts=True):
 """The three parts of the patch {-2..2} x {lo..hi} minus (0,y), y <= 0 (lo < 0 < hi). tops: radii of the legs above (0,hi), (+-1,hi), (+-2,hi); sides: radii of the outer legs of (+-2,y), y = lo..hi; s_low:"""
 def column(x):
  sg=F(-1)if flip and x<0 else F(1)
  out=[]
  for y in range(lo,hi+1):
   if x==0 and y<=0:
    continue
   legs,b=(),""
   if abs(x)==2:
    legs=(sg*sides[y-lo],)
   if y==hi:
    legs+=(sg*tops[abs(x)],)
   if y==lo:
    legs+=(sg*(s_low if abs(x)==1 else F(1)),)
   if x>-2 and not(x==1 and y<=0):
    b+="l"
   if x<2 and not(x==-1 and y<=0):
    b+="r"
   if y<hi:
    b+="u"
   if y>lo and(x!=0 or y>1):
    b+="d"
   if(x,y)in((-1,0),(0,1),(1,0)):
    b+="h"
   out.append((legs,x,y,b))
  return out
 dL,L,la=_site_network(column(-2)+column(-1))
 m=4**hi
 if not all_parts:
  return(dL,L.reshape(L.shape[0],L.shape[1],m,4)),(None,None),None
 dR,R,lr=_site_network(column(2)+column(1))
 dC,C,lc=_site_network(column(0))
 c0,c1=([("H",x,y)for y in range(1,hi+1)]for x in(0,1))
 check(la==c0+[("M",-1,0)]and lr==c1+[("M",1,0)]and lc==c0+c1+[("M",0,1)]and dC==[2],"patch labels")
 return(dL,L.reshape(L.shape[0],L.shape[1],m,4)),(dR,R.reshape(R.shape[0],R.shape[1],m,4)),C.reshape(2,2,m,m,4)
def _middle(C,cz,cv):
 """Matrices M[s'][s][(right bonds, z), (left bonds, x)]: column 0 together with the sum over the marks y, z of cz * 1 + cv * 2 (n_L.n_D + n_D.n_R + n_L.n_R) (weights 2/DENOM as in the other patches)."""
 check((abs(cz)+12*abs(cv))*peak(C)<(1<<40),"middle range")
 m=C.shape[2]
 M=np.zeros((2,2,m,4,m,4),dtype=np.int64)
 X=C.transpose(0,1,3,4,2)  # [s', s, right, y, left]
 M[:,:,:,0,:,0]+=cz*X[:,:,:,0]
 for k in(1,2,3):
  wt=cv*(2//DENOM[k])
  M[:,:,:,CONJ[k],:,0]+=wt*X[:,:,:,k]
  M[:,:,:,0,:,k]+=wt*X[:,:,:,CONJ[k]]
  M[:,:,:,CONJ[k],:,k]+=wt*X[:,:,:,0]
 return M.reshape(2,2,4*m,4*m)
def _half_tower(tc,tb):
 """|jb, m> = (S^-)^(jb-m)/(jb-m)! |jb, jb> in the product of spin jc and spin 1/2, jb = jc + 1/2 or jc - 1/2: {2m: {(2 m_c, s):"""
 v={(tc,0):1}if tb==tc+1 else{(tc,1):tc,(tc-2,0):-1}  # the second one: S^+ v = tc |jc,jc>|up> - 2 jc |jc,jc>|up> = 0
 out={tb:v}
 for tm in range(tb-2,-tb-1,-2):
  w={}
  for(mc,s),c in v.items():
   if mc>-tc:
    w[mc-2,s]=w.get((mc-2,s),0)+c*((tc-mc)//2+1)
   if s==0:
    w[mc,1]=w.get((mc,1),0)+c
  k=(tb-tm)//2
  check(all(c%k==0 for c in w.values()),"half tower: divided power")
  v={key:c//k for key,c in w.items()if c}
  out[tm]=v
 return out
def _limbs(X,base=20):
 """X = sum_k L_k 2^(base k) with 0 <= L_k < 2^base for all but the last limb, as float64 matrices."""
 out=[]
 while True:
  if peak(X)<(1<<base):
   out.append(X.astype(np.float64))
   return out
  out.append((X&((1<<base)-1)).astype(np.float64))
  X=X>>base
def _imatmul(P,Q):
 """Exact int64 product where one factor has small entries; the other one is split into limbs of 24 bits (float64 products, sums < 2^53)."""
 if peak(P)>peak(Q):
  return _imatmul(Q.T,P.T).T
 l1=int(np.abs(P).sum(axis=1).max())
 check(l1<(1<<28)and l1*peak(Q)<(1<<62),"imatmul range")
 Pf,out=P.astype(np.float64),0
 for k,q in enumerate(_limbs(Q,24)):
  out=out+(np.rint(Pf@q).astype(np.int64)<<(24*k))
 return out
def _acc_product(acc,P,Q,c,base=20):
 """acc[k] += coefficients of 2^(base k) in c * P @ Q (exact: every partial sum of the float64 products is an integer < 2^53)."""
 check(P.shape[1]*(1<<(2*base))<=(1<<52),"acc_product: exact float64 sums")
 Ql=Q if isinstance(Q,list)else _limbs(Q,base)
 c1,c0=divmod(abs(c),1<<base)
 check(c1<(1<<base),"acc_product: coefficient")
 sg=1 if c>0 else-1
 for i,p in enumerate(_limbs(P,base)):
  for j,q in enumerate(Ql):
   r=np.rint(p@q).astype(np.int64)
   for k,cc in((i+j,c0),(i+j+1,c1)):
    if cc:
     lo=r&((1<<30)-1)  # split r = hi 2^30 + lo, so that the products with cc < 2^20 stay far below 2^62
     hi=r>>30
     acc.setdefault((k,0),0)
     acc.setdefault((k,1),0)
     acc[k,0]=acc[k,0]+sg*cc*lo
     acc[k,1]=acc[k,1]+sg*cc*hi
def _digits(acc,base=20):
 """The integer matrix sum acc[k, e] 2^(base k + 30 e) as float64 limbs base 2^20 (all but the last one in [0, 2^20)) on its nonzero columns, and these columns."""
 if not acc:
  return[],np.zeros(0,dtype=np.int64)
 dig={}
 for(k,e),v in acc.items():
  check(peak(v)<(1<<40+20),"digits: accumulators")
  d,r=divmod(base*k+30*e,base)
  lo_,hi_=(v&((1<<10)-1))<<10 if r else v,v>>10 if r else None  # 30 = 20 + 10: v 2^10 = lo + hi 2^20
  for dd,w in((d,lo_),(d+1,hi_)):
   if w is not None:
    dig[dd]=dig[dd]+w if dd in dig else w
 out,carry,d,top=[],np.zeros_like(next(iter(dig.values()))),0,max(dig)
 while d<=top or peak(carry)>=(1<<base):
  v=dig.get(d,0)+carry
  if d>=top and peak(v)<(1<<base):
   carry,d=v,d+1
   break
  out.append(v&((1<<base)-1))
  carry,d=v>>base,d+1
 out.append(carry)
 nz=np.flatnonzero(sum((x!=0).any(axis=0)for x in out))
 return[x[:,nz].astype(np.float64)for x in out],nz
def _round_shift(dig,s,base=20):
 """x with |x - N / 2^s| <= 1/2, N = sum dig[d] 2^(base d), int64 matrices; exact carries."""
 check(all(peak(v)<(1<<60)for v in dig.values()),"round_shift: accumulators")
 top=max(dig)
 zero=np.zeros_like(dig[top])
 if s<=0:
  x=zero
  for d in range(top,-1,-1):
   check(peak(x)<(1<<40),"round_shift: size")
   x=(x<<base)+dig.get(d,zero)
  check(peak(x)<(1<<(62+s)),"round_shift: size")
  return x<<(-s)
 q,r=divmod(s-1,base)  # floor(N / 2^(s-1)), then (y + 1) >> 1 rounds N / 2^s to the nearest integer
 carry=zero
 for d in range(min(q,top+1)):  # digits below 2^(base q): only their carry matters
  carry=(dig[d]+carry if d in dig else carry)>>base
 x=zero
 for d in range(top,q,-1):  # Horner; floor((2^base x + v) / 2^r) = x 2^(base-r) + floor(v / 2^r) at digit q
  check(peak(x)<(1<<40),"round_shift: size")
  x=(x<<base)+(dig[d]if d in dig else 0)
 if q>top:
  carry=carry>>min(63,base*(q-top-1))
 v=carry+dig[q]if q in dig else carry
 check(peak(x)<(1<<(41+r)),"round_shift: size")
 return((x<<(base-r))+(v>>r)+1)>>1
def _scaled_limbs(Y,c,base=20):
 """c Y as float64 limbs base 2^20 (all but the last one in [0, 2^20)), |c| < 2^40."""
 check(abs(c)<(1<<40),"scaled limbs")
 out,carry=[],0
 while True:
  last=peak(Y)<(1<<base)
  v=(Y if last else Y&((1<<base)-1))*c+carry
  if last:
   while peak(v)>=(1<<base):
    out.append((v&((1<<base)-1)).astype(np.float64))
    v=v>>base
   out.append(v.astype(np.float64))
   return out
  out.append((v&((1<<base)-1)).astype(np.float64))
  carry,Y=v>>base,Y>>base
def _pd_residual(G,err_row,nb=384):
 """Exact: every symmetric real matrix M with sum_j |M_ij - G_ij| <= err_row[i] is positive definite. G: symmetric int64, diagonal < 2^51."""
 n=len(G)
 dg=np.diag(G).copy()
 if int(dg.min())<=0:
  return False
 check(int(dg.max())<(1<<51)and peak(G)<(1<<51)and n<=(1<<19)and nb<=1024 and peak(err_row)<(1<<62),"pd_residual input")
 for dl in(12,11,14,10):
  delta=int(dg.min())>>dl
  L=np.zeros((n,n))
  ok=True
  for k0 in range(0,n,nb):
   k1=min(n,k0+nb)
   C=G[k0:,k0:k1].astype(np.float64)
   C[np.arange(k1-k0),np.arange(k1-k0)]-=float(delta)
   if k0:
    C-=L[k0:,:k0]@L[k0:k1,:k0].T
   try:
    D=np.linalg.cholesky(C[:k1-k0])
   except np.linalg.LinAlgError:
    ok=False
    break
   L[k0:k1,k0:k1]=D
   if k1<n:
    L[k1:,k0:k1]=C[k1-k0:]@np.linalg.inv(D).T
  if not ok or not(L.max()<2.0**26 and L.min()>-(2.0**26)):  # also rejects nan
   continue
  np.rint(L,out=L)
  off,sq=np.zeros(n,dtype=np.int64),np.zeros(n,dtype=np.int64)  # sum_j |R_ij| and the row sums of L_ij^2
  for j0 in range(0,n,nb):  # an entry (below 2^26) of L has a square below 2^52
   X=L[j0:,j0:j0+nb].astype(np.int64)
   check(peak(X)<(1<<26),"pd_residual: entries of L")
   sq[j0:]+=(X*X).sum(axis=1)  # at most nb 2^52 <= 2^62 more than the last checked value, so no wrap-around
   check(int(sq.max())<(1<<52),"pd_residual: exact float64 sums (Cauchy-Schwarz)")
  for j0 in range(0,n,nb):  # columns j0..j1-1, rows j0..n-1 (R is symmetric); L is lower triangular: only its columns 0..j1-1 occur
   j1=min(n,j0+nb)
   R=G[j0:,j0:j1]-np.rint(L[j0:,:j1]@L[j0:j1,:j1].T).astype(np.int64)
   R[np.arange(j1-j0),np.arange(j1-j0)]-=delta
   if peak(R)>=(1<<42):  # > delta (delta <= 2^51 / 2^10), so the test fails for this delta; otherwise off <= n 2^42 <= 2^61
    ok=False
    break
   np.abs(R,out=R)
   off[j0:]+=R.sum(axis=1)
   off[j0:j1]+=R[j1-j0:].sum(axis=0)
  if ok and bool((off+err_row<delta).all()):
   return True
 return False
def _reduced(ir,X):
 """All reduced tables {(j1, m1, j2, m2): (<j1, m1, alpha| X[channel] |j2, m2, beta> as [n1 n2, channels], their nonzero channels)} of one part."""
 nb,ch=X.shape[0],X.shape[2]
 keys=[(t,m)for t in ir for m in ir[t]]
 V=np.concatenate([ir[t][m]for t,m in keys],axis=1)  # all basis vectors, square
 pos,k={},0
 for t,m in keys:
  pos[t,m]=(k,k+ir[t][m].shape[1])
  k+=ir[t][m].shape[1]
 X=_imatmul(X.transpose(0,2,1).reshape(nb*ch,nb),V).reshape(nb,ch*nb)
 X=_imatmul(V.T,X).reshape(nb,ch,nb)
 tab={}
 for a in keys:
  for b in keys:
   Y=X[pos[a][0]:pos[a][1],:,pos[b][0]:pos[b][1]].transpose(0,2,1).reshape(-1,ch)
   nz=np.flatnonzero(Y.any(axis=0))
   tab[a+b]=(np.ascontiguousarray(Y[:,nz]),nz)
 return tab
def _stacked_product(parts):
 """Digits (base 2^20) of the sum of the products P Q over parts [(limbs of P, limbs of Q)]; every float64 sum is an integer <= 2^52."""
 check(sum(p[0].shape[1]for p,_ in parts)<=1<<12,"stacked product: exact float64 sums")
 np_,nq=max(len(p)for p,_ in parts),max(len(q)for _,q in parts)
 pl=[np.concatenate([p[k]if k<len(p)else np.zeros_like(p[0])for p,_ in parts],axis=1)for k in range(np_)]
 ql=[np.concatenate([q[k]if k<len(q)else np.zeros_like(q[0])for _,q in parts],axis=0)for k in range(nq)]
 out=[]
 for d in range(np_+nq-1):  # at most 2^4 terms of size 2^52 each
  terms=[pl[i]@ql[d-i]for i in range(np_)if 0<=d-i<nq]
  x=np.rint(terms[0]).astype(np.int64)
  for y in terms[1:]:
   x+=np.rint(y).astype(np.int64)
  out.append(x)
 check(np_<=16,"stacked product: terms")
 return dict(enumerate(out))
def _spin_block(irL,irR,redL,redR,M,tJ):
 """The operator on the multiplicity space of total spin J = tJ/2, scaled by a positive diagonal congruence: (G, err_row). States:"""
 half={(tc,tb):_half_tower(tc,tb)for tc in irR for tb in(tc+1,tc-1)if tb>=0}
 st=[(b,ta)for b in half for ta in irL if abs(ta-b[1])<=tJ<=ta+b[1]and(ta+b[1]-tJ)%2==0]
 if not st:
  return np.zeros((0,0),dtype=np.int64),np.zeros(0,dtype=np.int64)
 nL,nR={t:irL[t][t].shape[1]for t in irL},{t:irR[t][t].shape[1]for t in irR}
 size={p:nR[p[0][0]]*nL[p[1]]for p in st}
 off,n={},0
 for p in st:
  off[p]=n
  n+=size[p]
 coup={p:_coupling(p[1],p[0][1],tJ)for p in st}
 def qtab(b1,m1,b2,m2,fl=False):
  """<b1, m1| column 0 and right part |b2, m2> as limbs base 2^20 [n_c1 n_c2, channels] (a float array if fl)."""
  acc,tot,todo={},0,[]
  for(mc1,s1),c1 in half[b1][m1].items():
   for(mc2,s2),c2 in half[b2][m2].items():
    Y,nz=redR[b1[0],mc1,b2[0],mc2]
    if len(nz):
     todo.append((Y,M[s1,s2][nz],c1*c2))
  if fl:
   for Y,m,c in todo:
    tot=tot+(float(c)*Y.astype(np.float64))@m.astype(np.float64)
   return tot
  if not todo:
   return _digits(acc)
  cols=np.flatnonzero(sum(m.any(axis=0)for _,m,_ in todo))  # all other columns of the sum are zero
  if not len(cols):
   return[],cols
  for Y,m,c in todo:
   _acc_product(acc,Y,m[:,cols],c)
  dig,nz=_digits(acc)
  return dig,cols[nz]
 # scaling: G_ij = N_ij / lam * 2^(f1 + f2 - g) u_i u_j, u_i integers (float proposals; any positive values are valid)
 U,fb,qf={},{},{}
 for p in st:
  b,ta=p
  c,lam=coup[p]
  d=0
  for tm,cm in c.items():
   if(b,tJ-tm,tJ-ta)not in qf:
    q=qtab(b,tJ-tm,b,tJ-ta,True)
    k=nR[b[0]]
    qf[b,tJ-tm,tJ-ta]=q[np.arange(k)*(k+1)]if not np.isscalar(q)else np.zeros((k,M.shape[3]))
   Y,nz=redL[ta,tm,ta,ta]
   k=nL[ta]
   d=d+float(cm)*(qf[b,tJ-tm,tJ-ta][:,nz]@Y[np.arange(k)*(k+1)].astype(np.float64).T)
  d=(d/float(lam)).ravel()  # states ordered (right multiplicity, left multiplicity)
  if d.min()<=0:
   return None
  want=2.0**25/np.sqrt(d)  # d_i^2 M_ii = 2^50
  fb[p]=math.floor(math.log2(want.max()))-11
  U[p]=np.maximum(1,np.rint(want/2.0**fb[p])).astype(np.int64)
  check(int(U[p].max())<=4096,"spin block: scaling")
 G=np.zeros((n,n),dtype=np.int64)
 err=np.zeros(n,dtype=object)
 bs=list(dict.fromkeys(b for b,_ in st))
 for i1,b1 in enumerate(bs):
  for b2 in bs[i1:]:
   A1,A2=[ta for b,ta in st if b==b1],[ta for b,ta in st if b==b2]
   nb1,nb2=nR[b1[0]],nR[b2[0]]
   for a2 in A2:
    rows=[a1 for a1 in A1 if b1!=b2 or a1<=a2]
    parts={a1:[]for a1 in rows}
    for tm in sorted({m for a1 in rows for m in coup[b1,a1][0]}):
     use=[a1 for a1 in rows if tm in coup[b1,a1][0]]
     if abs(tJ-tm)>b1[1]or not use:
      continue
     qd,qnz=qtab(b1,tJ-tm,b2,tJ-a2)
     for a1 in use:
      Y,nz=redL[a1,tm,a2,a2]
      cc,i,j=np.intersect1d(nz,qnz,return_indices=True)
      if len(cc):
       parts[a1].append((_scaled_limbs(Y[:,i],coup[b1,a1][0][tm]),[x[:,j].T for x in qd]))
    lam=coup[b2,a2][1]
    pn,qn=lam.denominator,lam.numerator  # 1/lam = pn/qn
    for a1 in rows:
     p1,p2=(b1,a1),(b2,a2)
     if not parts[a1]:
      continue
     acc=_stacked_product(parts[a1])
     extra=8  # guard bits: x = N / 2^s with s = -(f1 + f2) - extra
     x=_round_shift(acc,-(fb[p1]+fb[p2])-extra)
     x=x.reshape(nL[a1],nL[a2],nb1,nb2).transpose(2,0,3,1).reshape(size[p1],size[p2])
     check(peak(x)*pn<(1<<61),"spin block: rational factor")
     y=(2*x*pn+qn)//(2*qn)
     u1,u2=U[p1],U[p2]
     check(float((np.abs(y).astype(np.float64)*u1[:,None]*u2[None,:]).max())<2.0**61,"spin block: congruence")
     z=(y*u1[:,None]*u2[None,:]+(1<<(extra-1)))>>extra
     # |z - G_exact| <= 1/2 + (pn/(2 qn) + 1/2) u_i u_j / 2^extra
     e2=(F(pn,2*qn)+F(1,2))/2**extra
     s1,s2=int(u1.sum()),int(u2.sum())
     o1,o2=off[p1],off[p2]
     if p1==p2:
      z=np.triu(z)+np.triu(z,1).T  # the exact matrix is symmetric
      err[o1:o1+size[p1]]+=ceil(F(size[p1],2)+e2*int(u1.max())*s1)
      G[o1:o1+size[p1],o1:o1+size[p1]]=z
     else:
      err[o1:o1+size[p1]]+=ceil(F(size[p2],2)+e2*int(u1.max())*s2)
      err[o2:o2+size[p2]]+=ceil(F(size[p1],2)+e2*int(u2.max())*s1)
      G[o1:o1+size[p1],o2:o2+size[p2]]=z
      G[o2:o2+size[p2],o1:o1+size[p1]]=z.T
 return G,err.astype(np.int64)
def certify_spin_patch(name,lo,hi,s_low,tops,sides,lo_f,hi_f):
 """Certify lo_f <= A <= hi_f on the patch {-2..2} x {lo..hi} minus (0,y), y <= 0 (README section Q)."""
 redR=None
 for label,flip,bf,sgn in(("lo",True,lo_f,1),("hi",False,hi_f,-1)):
  (dL,L),(dR,R),C=_patch_parts(lo,hi,s_low,tops,sides,flip,redR is None)
  if redR is None:  # the right part and column 0 are the same in both tests
   C0,irR=C,_irreps(tuple(dR))
   redR=_reduced(irR,R.reshape(R.shape[0],R.shape[1],-1))
  irL,C=_irreps(tuple(dL)),C0
  del R
  M=_middle(C,sgn*6*(bf.denominator-bf.numerator),sgn*bf.denominator)
  redL=_reduced(irL,L.reshape(L.shape[0],L.shape[1],-1))
  del L
  dims={}
  for tJ in range(max(irL)+max(irR)+1,-1,-2):  # every total spin that occurs
   res=_spin_block(irL,irR,redL,redR,M,tJ)
   check(res is not None,f"spin patch {name} {label} 2J={tJ}: diagonal")
   G,err=res
   del res
   dims[tJ]=len(G)
   ok=_pd_residual(G,err)
   del G
   check(ok,f"spin patch {name} {label} 2J={tJ}: PD failed")
  check(sum((tJ+1)*d for tJ,d in dims.items())==2*prod(dL)*sum((tj+1)*t[tj].shape[1]for tj,t in irR.items()),"spin patch: all sectors")
 r_osc=certify_log_ratio(hi_f,lo_f,10**6)
 print(f"spin patch {name}, rows {lo}..{hi}: [{lo_f}, {hi_f}], osc <= {r_osc}, multiplicities {dims}",flush=True)
 return lo_f,hi_f,r_osc
def certify_8site(name,s_L,r_ct,r_tm,lo_f,hi_f):
 """Certify lo_f <= A <= hi_f on the 8-site (3x3 minus center) patch."""
 p=F(3,5)
 for label,mask,bf,sgn_test in(("lo",15,lo_f,1),("hi",0,hi_f,-1)):
  a,b,c,d,e,f,g,h,i=tuple((-1)**((mask>>k)&1)for k in range(9))
  specs=[((a*s_L,b*p),0,1,0,0,1),((c*F(1),),1,1,1,0,0),((d*p,d*r_ct),0,1,0,1,0),((),1,1,1,0,1),((e*r_tm,),1,1,0,1,0),((f*F(1),),1,1,1,0,0),((g*p,g*r_ct),1,0,0,1,0),((h*p,i*s_L),1,0,0,0,1),]
  sides=[site_tensor_ud(*sp)for sp in specs]
  rows,planes=zip(*sides)
  def ends(t):
   return t[:,:,:,0,0,:].transpose(3,0,1,2)
  def join(x,y):
   x0,y0=x[:,:,:,:,0,:],y[:,:,:,0,:,0]
   check(peak(x0)*peak(y0)*4<(1<<63),"8site join")
   u=np.einsum("alruh,bxyu->hablxry",x0,y0)
   return u.reshape(x0.shape[-1],x0.shape[0]*y0.shape[0],x0.shape[1]*y0.shape[1],x0.shape[2]*y0.shape[2])
  L=ends(planes[0])
  X=join(planes[1],planes[2])[0]
  C=join(planes[3],planes[4])
  Y=join(planes[5],planes[6])[0]
  R=ends(planes[7])
  ix,iy,w=block_indices(rows,4)
  check(w==462,f"8site dim {w}")
  tL=[chain(l,X)[:,0,:]for l in L]
  tR=[chain(Y,z)for z in R]
  pairs={(0,0,0):1}
  for f0,g0 in((0,1),(1,2),(0,2)):
   for k in(1,2,3):
    j=[0,0,0]
    j[f0],j[g0]=k,CONJ[k]
    pairs[tuple(j)]=2//DENOM[k]
  Z=np.zeros(w*w,dtype=np.int64)
  V=np.zeros_like(Z)
  mag=0
  for(x,y,z),wgt in pairs.items():
   l=tL[x]
   pm=chain(C[y],tR[z])[:,:,0]
   mag+=peak(l)*peak(pm)*l.shape[1]*wgt
   check(mag<(1<<63),"8site int64")
   u=((l[ix]*pm[iy]).sum(axis=1))*wgt
   if x==y==z==0:
    Z+=u
   else:
    V+=u
  Z,V=Z.reshape(w,w),V.reshape(w,w)
  div=gcd(int(np.gcd.reduce(Z.ravel())),int(np.gcd.reduce(V.ravel())))
  check(div>0,"8site gcd")
  Z//=div
  V//=div
  ac=6*(bf.denominator-bf.numerator)
  bc=bf.denominator
  check(abs(ac)*peak(Z)+bc*peak(V)<(1<<63),"8site M int64")
  check(positive_30(sgn_test*(ac*Z+bc*V)),f"8site {name} {label} PD failed")
 r_osc=certify_log_ratio(hi_f,lo_f)
 print(f"patch 8-site {name}: [{lo_f}, {hi_f}], osc <= {r_osc}",flush=True)
 return lo_f,hi_f,r_osc
def certify_5site_row2(lo_f,hi_f):
 """Certify lo_f <= A <= hi_f on the 5-site Row 2 patch (s = 2/5, dim = 66)."""
 p=F(3,5)
 for label,sgn,bf,sgn_test in(("lo",(-1,-1,-1,-1,1,1,1,1,1),lo_f,1),("hi",(1,)*9,hi_f,-1)):
  specs=[((sgn[0]*F(2,5),sgn[1]*p),0,1,0,0,1),((sgn[2]*F(1),sgn[2]*F(1)),1,1,0,0,0),((sgn[4]*F(1),),1,1,0,0,1),((sgn[5]*F(1),sgn[5]*F(1)),1,1,0,0,0),((sgn[7]*p,sgn[8]*F(2,5)),1,0,0,0,1),]
  sides=[site_tensor_ud(*sp)for sp in specs]
  rows=tuple(x[0]for x in sides)
  pl=[x[1][:,:,:,0,0,:].transpose(3,0,1,2)for x in sides]
  ix,iy,w=block_indices(rows,2)
  check(w==66,f"5site dim {w}")
  tL=[chain(m,pl[1][0])[:,0,:]for m in pl[0]]
  tR=[chain(pl[3][0],m)for m in pl[4]]
  pairs={(0,0,0):1}
  for f0,g0 in((0,1),(1,2),(0,2)):
   for k in(1,2,3):
    j=[0,0,0]
    j[f0],j[g0]=k,CONJ[k]
    pairs[tuple(j)]=2//DENOM[k]
  Z=np.zeros(w*w,dtype=np.int64)
  V=np.zeros_like(Z)
  mag=0
  for(x,y,z),wgt in pairs.items():
   l=tL[x]
   pm=chain(pl[2][y],tR[z])[:,:,0]
   mag+=peak(l)*peak(pm)*l.shape[1]*wgt
   check(mag<(1<<63),"5site int64")
   u=((l[ix]*pm[iy]).sum(axis=1))*wgt
   if x==y==z==0:
    Z+=u
   else:
    V+=u
  Z,V=Z.reshape(w,w),V.reshape(w,w)
  div=gcd(int(np.gcd.reduce(Z.ravel())),int(np.gcd.reduce(V.ravel())))
  Z//=div
  V//=div
  ac=6*(bf.denominator-bf.numerator)
  bc=bf.denominator
  check(abs(ac)*peak(Z)+bc*peak(V)<(1<<63),"5site M int64")
  check(positive_30(sgn_test*(ac*Z+bc*V)),f"5site {label} PD failed")
 r_osc=certify_log_ratio(hi_f,lo_f)
 print(f"patch 5-site Row 2: [{lo_f}, {hi_f}], osc <= {r_osc}",flush=True)
 return lo_f,hi_f,r_osc
def certify_4nbr_ring(lo_q,hi_q):
 """Certify quadratic part lo_q <= 1 + (1/3) sum_{i<j} n_i.n_j <= hi_q on the 8-site 4-nbr ring (dim = 262)."""
 p=F(3,5)
 for label,signs,bf,sgn_test in(("lo",(1,1,1,-1,-1,-1,-1,1),lo_q,1),("hi",(1,)*8,hi_q,-1)):
  pieces=[]
  for i in range(8):
   sp=((signs[i]*p,),1,1,0,0,1)if i%2==0 else((signs[i]*F(1),signs[i]*F(1)),1,1,0,0,0)
   r,arr=site_tensor_ud(*sp)
   pieces.append((r,arr[:,:,:,0,0,:].transpose(3,0,1,2)))
  rows=tuple(x[0]for x in pieces)
  t=[x[1]for x in pieces]
  ix,iy,w=block_indices(rows,4)
  check(w==262,f"4nbr dim {w}")
  pairs_r=[[chain(m,t[i+1][0])for m in t[i]]for i in range(0,8,2)]
  terms=[((0,0,0,0),1)]
  for a,b in((0,1),(0,2),(0,3),(1,2),(1,3),(2,3)):
   for c in(1,2,3):
    h_t=[0,0,0,0]
    h_t[a],h_t[b]=c,CONJ[c]
    terms.append((tuple(h_t),2//DENOM[c]))
  Z=np.zeros(w*w,dtype=np.int64)
  V=np.zeros_like(Z)
  mag=0
  for(h0,h1,h2,h3),wgt in terms:
   left=chain(pairs_r[0][h0],pairs_r[1][h1])
   right=chain(pairs_r[2][h2],pairs_r[3][h3])
   lm=left.reshape(len(left),-1)
   rm=right.transpose(0,2,1).reshape(len(right),-1)
   mag+=peak(lm)*peak(rm)*lm.shape[1]*wgt
   check(mag<(1<<63),"4nbr int64")
   u=((lm[ix]*rm[iy]).sum(axis=1))*wgt
   if h0==h1==h2==h3==0:
    Z+=u
   else:
    V+=u
  Z,V=Z.reshape(w,w),V.reshape(w,w)
  div=gcd(int(np.gcd.reduce(Z.ravel())),int(np.gcd.reduce(V.ravel())))
  Z//=div
  V//=div
  ac=6*(bf.denominator-bf.numerator)
  bc=bf.denominator
  check(abs(ac)*peak(Z)+bc*peak(V)<(1<<63),"4nbr M int64")
  check(positive_30(sgn_test*(ac*Z+bc*V)),f"4nbr {label} PD failed")
 q4=F(3,5)**4/5
 lo_full,hi_full=lo_q-q4,hi_q+q4
 r_osc=certify_log_ratio(hi_full,lo_full,10**6)
 print(f"patch 4-nbr ring: [{lo_full}, {hi_full}], osc <= {r_osc}",flush=True)
 return lo_full,hi_full,r_osc
 # 6. Exact integer walk barriers (terminal, return_mass, ray_upper, bare_walk)
D=((1,0),(-1,0),(0,1),(0,-1))
Z_GRID=1<<26
def up(a):
 return ceil(a*Z_GRID)
@lru_cache(None)
def histories(m):
 keys=[((0,0),)]
 index={keys[0]:0}
 table,flags=[],[]
 for path in keys:
  r=(0,0)in path[1:]
  block=set()
  for i,j in pairwise(path):
   if i==(0,0):
    block.add(j)
   if j==(0,0):
    block.add(i)
  to,ty=[],[]
  for dx,dy in D:
   if(dx,dy)in block:
    to.append(0)
    ty.append(3)
    continue
   nxt=[(0,0)]
   for k,(x,y)in enumerate(path,1):
    x-=dx
    y-=dy
    if k+abs(x)+abs(y)>m:
     break
    nxt.append((x,y))
   h=tuple(nxt)
   if h not in index:
    index[h]=len(keys)
    keys.append(h)
   to.append(index[h])
   ty.append(2 if r else 0 if len(path)>1 and path[1]==(-dx,-dy)else 1)
  table.append(to)
  flags.append(ty)
 start=tuple(table[0])
 table[0]=[0]*4
 flags[0]=[3]*4
 return keys,start,np.asarray(table,dtype=np.int32),np.asarray(flags,dtype=np.int32)
@lru_cache(None)
def boxes(R):
 points=list(product(range(-R,R+1),repeat=2))
 idx={p:i for i,p in enumerate(points)}
 n=len(points)
 dest=np.empty((4,n),np.int32)
 wall=np.empty((4,n),bool)
 miss=np.full(n,4,np.int32)
 for i,(x,y)in enumerate(points):
  for j,(dx,dy)in enumerate(D):
   b,c=x+dx,y+dy
   dest[j,i]=idx[max(-R,min(R,b)),max(-R,min(R,c))]
   wall[j,i]=x*dx+y*dy==-R
   if b==c==0:
    miss[i]=j
 return points,idx,dest,[np.flatnonzero(row)for row in wall],miss
def solve_supersol_p(nt,ns,layers,blk,v_id,pv):
 """Propose p via Collatz-accelerated float64, then verify exact int64 supersolution."""
 slack=1.5/Z_GRID
 pvf=pv/Z_GRID
 layers_f=[(r,c,bd,aa/Z_GRID)for r,c,bd,aa in layers]
 pf=np.zeros((nt,ns),dtype=np.float64)
 pf[v_id,1:]=pvf
 prev_d=None
 for it in range(220):
  zf=np.full_like(pf,slack)
  zf[:,0]=0.0
  for rows,cols,bd,aaf in layers_f:
   x=pf[rows,cols]
   x[bd]=np.maximum(x[bd],pf[bd[:,None],cols])
   zf+=aaf*x
  zf[blk,:]=0.0
  zf[v_id,1:]=pvf
  d=zf-pf
  pf=zf
  if it>=25 and prev_d is not None:
   mask=prev_d>1e-13
   if not mask.any():
    break
   rho=float(np.max(d[mask]/prev_d[mask]))
   if rho<0.995 and float(d.max())<1e-4:
    pf=pf+np.maximum(d,0.0)*(1.05/(1.0-rho))
    pf[blk,:]=0.0
    pf[v_id,1:]=pvf
    break
  prev_d=d
 p=np.ceil(pf*Z_GRID).astype(np.int64)
 p[:,0]=0
 p[blk,:]=0
 p[v_id,1:]=pv
 for _ in range(120):
  check(int(p.min())>=0 and int(p.max())<=32*Z_GRID,"p range")
  z=np.zeros_like(p)
  for rows,cols,bd,aa in layers:
   x=p[rows,cols]
   x[bd]=np.maximum(x[bd],p[bd[:,None],cols])
   z+=aa*x
  z=(z+Z_GRID-1)//Z_GRID
  z[blk,:]=0
  z[v_id,1:]=pv
  if bool((z<=p).all()):
   break
  p=np.maximum(p,z)
 else:
  raise RuntimeError("p supersolution failed")
 check(bool(np.all(p[:,0]==0)),"p sentinel")
 return p
# ---- NEW DEPARTURE WEIGHTS (README section DW) ----
@lru_cache(None)
def adv_states(m):
 """States (record of #300677 with memory m; subset of the present site and its four neighbours that is known to be visited or removed). Rows: one per choice of the adversary;"""
 index,states,rows={},[None],[]
 def step(path,ghosts,d):
  dx,dy=D[d]
  nxt=[(0,0)]
  for k,(x,y)in enumerate(path,1):
   x-=dx
   y-=dy
   if k+abs(x)+abs(y)>m:
    break
   nxt.append((x,y))
  g=frozenset((x-dx,y-dy)for x,y in ghosts if abs(x-dx)+abs(y-dy)<=1 and(x-dx,y-dy)not in nxt[1:])
  key=(tuple(nxt),g)
  if key not in index:
   index[key]=len(states)
   states.append(key)
  return index[key]
 start=tuple(step(((0,0),),frozenset(),d)for d in range(4))
 i=0
 while i+1<len(states):
  i+=1
  path,ghosts=states[i]
  used={b if a==(0,0)else a for a,b in pairwise(path)if(0,0)in(a,b)}
  back=D.index(path[1])
  ahead=back^1
  left,right=[e for e in range(4)if e not in(back,ahead)]
  live=[e for e in(left,ahead,right)if D[e]not in used]
  if(0,0)in path[1:]:
   rows.append((i,{e:(step(path,ghosts,e),7)for e in live}))
   continue
  if(0,0)in ghosts:
   rows+=[(i,{e:(step(path,ghosts-{(0,0)},e),7)})for e in live]
   continue
  nl,ns,nr=D[left],D[ahead],D[right]
  cl,cr=(nl[0]+ns[0],nl[1]+ns[1]),(nr[0]+ns[0],nr[1]+ns[1])
  pl,pr={nl,ns,cl},{nr,ns,cr}
  seen=set(path[1:])|ghosts
  fl,fr=not pl&seen,not pr&seen
  opts=[()]
  if fl:
   opts+=[(nl,),(cl,)]
  if fr:
   opts+=[(nr,),(cr,)]
  if fl or fr:
   opts+=[(ns,)]
  if fl and fr:
   opts+=[(a,b)for a in(nl,cl)for b in(nr,cr)]
  for o in opts:
   known=seen|set(o)
   a,b=not pl&known,not pr&known
   r={}
   for e in live:
    other=b if e==left else a
    c=a+b if e==ahead else(3 if a+b==0 else 6 if a+b==2 else 4 if other else 5)
    r[e]=(step(path,ghosts|set(o),e),c)
   rows.append((i,r))
 st=np.array([r[0]for r in rows],dtype=np.int64)
 nx=np.zeros((len(rows),4),dtype=np.int64)
 cl=np.full((len(rows),4),8,dtype=np.int64)
 for j,(_,r)in enumerate(rows):
  for e,(t,c)in r.items():
   nx[j,e],cl[j,e]=t,c
 first=np.flatnonzero(np.r_[True,st[1:]!=st[:-1]])
 check(len(first)==len(states)-1 and bool((st[first]==np.arange(1,len(states))).all()),"DW: one group of rows per state")
 return states,start,st,nx,cl,first
def adv_weights(c,eps):
 """README DW2: per class 0..6 an upper bound of rho = B/A and a lower bound of A, when a free pair has correlation >= c and every pair >= -eps."""
 cap=1+F(4,5)*eps/(1-eps)
 out=[]
 for n,fg in((0,-eps),(1,-eps),(2,-eps),(0,-eps),(1,c),(1,-eps),(2,c)):
  a=1+(n*c-(3-n)*eps)/3
  check(c>=-eps and a>0,"DW: free pair")
  out.append((min(cap,(1+fg/5)/a),a))
 return out
def adv_free_pair(co,cp,eps):
 """README DW1: lower bound of the correlation of two perpendicular neighbours with a free corner, co, cp upper bounds of the correlations at the two departures."""
 check(1+(co+2*cp)/3<F(5,3)*(1-eps/5),"DW1: rho decreases in every correlation")
 return((1+cp/5)/(3*(1+(co+2*cp)/3)))**2-eps
def adv_terminal(m,t,rho,label,any_end=False,parts=False):
 """README RC1 with the weights of DW: least integers a >= 1 on the end states, a_i >= max over the rows of sum_e w t^{dx(e)} a_{i'}."""
 states,start,st,nx,cl,first=adv_states(m)
 w=[x/3 for x,_ in rho]+[F(1,5),F(0)]
 coef=np.array([[up(a*t**dx)for dx,_ in D]for a in w],dtype=np.int64)
 check(0<=int(coef.min())and int(coef.max())<=Z_GRID,"terminal coef range")
 c=coef[cl,np.arange(4)]
 a=np.array([0]+[Z_GRID if any_end or all(x<0 for x,_ in p[1:])else 0 for p,_ in states[1:]],dtype=np.int64)
 for j in range(9000):
  check(0<=int(a.min())and int(a.max())<=32*Z_GRID,"terminal state range")
  b=a.copy()
  b[1:]=np.maximum(a[1:],np.maximum.reduceat(((c*a[nx]).sum(axis=1)+Z_GRID-1)//Z_GRID,first))
  if bool((b==a).all()):
   break
  a=b
 else:
  raise RuntimeError(f"terminal barrier failed: {label}")
 d_val=t*F(int(max(a[list(start)])),Z_GRID)
 print(f"terminal {label} (m={m}, t={t}): {len(states)} states, {len(st)} rows, {j} iters, D={float(d_val):.6f}",flush=True)
 if parts:  # a(s) t^(1, -1, 0) for a start towards the face, away from it, parallel to it (README (2b))
  q=[F(int(a[i]),Z_GRID)for i in start]
  return d_val,(t*q[0],q[1]/t,max(q[2:]))
 return d_val
class AdvBox:
 """Walk sums in the clipped box |z| <= R with the states of adv_states(m); integer supersolutions, verified for every row (README DW4)."""
 def __init__(self,R,m):
  self.R,self.n=R,2*R+1
  self.states,self.start,self.st,self.nx,self.cl,self.first=adv_states(m)
  self.ns=len(self.states)
  self.group=np.repeat(np.arange(self.ns-1),np.diff(np.r_[self.first,len(self.st)]))
  n,r=self.n,np.arange(self.n)
  xx,yy=np.meshgrid(r,r,indexing="ij")
  self.pos=xx*n+yy
  self.dest,self.alt=[],[]  # clipped successor position, and the second possibility of an inward step from the wall
  for dx,dy in D:
   self.dest.append((np.clip(xx+dx,0,n-1)*n+np.clip(yy+dy,0,n-1)).ravel())
   wall=((xx-R)*dx+(yy-R)*dy==-R).ravel()
   self.alt.append(np.where(wall,self.pos.ravel(),self.dest[-1]))
 def at(self,x,y):
  return(x+self.R)*self.n+y+self.R
 def gather(self,V,j):
  """V (positions x states) at the successor of every row for direction j: the larger of the two possible positions."""
  S=np.maximum(V[self.dest[j]],V[self.alt[j]])
  return S[:,self.nx[:,j]]
 def solve(self,coef,zero,value,src,label,warm=None):
  """Integers V >= max over rows (sum_j coef_j[row] V(successor) + src[row]) (units 1/Z_GRID, coef on the grid Z_GRID, src in units 1/Z_GRID^2), V = 0 at the positions zero, V = v at the position p for value = (p, v)."""
  np_,ns,rows=self.n**2,self.ns,len(self.st)
  cf=[c/Z_GRID for c in coef]
  sf=None if src is None else np.broadcast_to(src,(np_,rows))/Z_GRID**2
  slack=64.0/Z_GRID
  def fix(Z,v):
   Z[:,0]=0
   for p in zero:
    Z[p]=0
   if value is not None:
    Z[value[0],1:]=v
  V=np.zeros((np_,ns))if warm is None else warm.copy()
  fix(V,None if value is None else value[1]/Z_GRID)
  base=np.arange(np_)[:,None]
  for sweep in range(80):
   # choose the best row (and the better position at the walls) for the present V, then iterate this linear system
   Z=np.zeros((np_,rows))if sf is None else sf.copy()
   for j in range(4):
    Z+=self.gather(V,j)*cf[j]
   best=np.maximum.reduceat(Z,self.first,axis=1)
   hit=Z>=best[:,self.group]
   col=np.where(hit,np.arange(rows)[None,:],rows)
   sel=np.minimum.reduceat(col,self.first,axis=1)
   new=np.zeros_like(V)
   new[:,1:]=best+slack
   fix(new,None if value is None else value[1]/Z_GRID)
   gap=float((new-V).max())
   if sweep and gap<2e-7:
    break
   ix,wt=[],[]
   for j in range(4):
    t=self.nx[sel,j]
    d0,d1=self.dest[j][:,None],self.alt[j][:,None]
    ix.append(np.where(V[d1,t]>V[d0,t],d1,d0)*ns+t)
    wt.append(cf[j][sel])
   s0=slack if sf is None else sf[base,sel]+slack
   V=new
   for it in range(40):
    f=V.ravel()
    W=np.zeros_like(V)
    W[:,1:]=sum(w*f.take(i)for w,i in zip(wt,ix))+s0
    fix(W,None if value is None else value[1]/Z_GRID)
    dm=float((W-V).max())
    V=W
    if dm<5e-8:
     break
  U=np.ceil(V*Z_GRID).astype(np.int64)+1
  fix(U,None if value is None else value[1])
  for _ in range(200):
   check(int(U.min())>=0 and int(U.max())<=32*Z_GRID,"DW: range")
   Z=np.zeros((np_,rows),dtype=np.int64)if src is None else np.broadcast_to(src,(np_,rows)).copy()
   for j in range(4):
    Z+=self.gather(U,j)*coef[j]
   Y=np.zeros_like(U)
   Y[:,1:]=(np.maximum.reduceat(Z,self.first,axis=1)+Z_GRID-1)//Z_GRID
   fix(Y,None if value is None else value[1])
   if bool((Y<=U).all()):
    return U
   U=np.maximum(U,Y)
  raise RuntimeError(f"DW supersolution failed: {label}")
 def slack_direction(self,coef,zero,label):
  """Integer S (units 2^-10) with S >= 1 + max over rows (sum_j coef_j S(successor)): adding r S to an array with residual <= r gives a supersolution."""
  S=self.solve(coef,zero,None,np.full((1,len(self.st)),Z_GRID**2>>16,dtype=np.int64),label)  # source 2^-16 to stay in range
  return S.astype(np.float64)*65536*1.0001/Z_GRID
 def solve_near(self,coef,zero,src,S,label,tol=2e-5,warm=None):
  """As solve() with values 0 at zero: an approximate float solution (residual <= about tol) plus tol * S, verified in integers for every row."""
  np_,ns,rows=self.n**2,self.ns,len(self.st)
  cf=[c/Z_GRID for c in coef]
  sf=src/Z_GRID**2
  base=np.arange(np_)[:,None]
  V=np.zeros((np_,ns))if warm is None else warm
  for sweep in range(60):
   Z=sf.copy()
   for j in range(4):
    Z+=self.gather(V,j)*cf[j]
   best=np.maximum.reduceat(Z,self.first,axis=1)
   new=np.zeros_like(V)
   new[:,1:]=best
   new[zero]=0
   gap=float((new-V).max())
   if sweep and gap<tol:
    break
   col=np.where(Z>=best[:,self.group],np.arange(rows)[None,:],rows)
   sel=np.minimum.reduceat(col,self.first,axis=1)
   ix,wt=[],[]
   for j in range(4):
    t=self.nx[sel,j]
    d0,d1=self.dest[j][:,None],self.alt[j][:,None]
    ix.append(np.where(V[d1,t]>V[d0,t],d1,d0)*ns+t)
    w=cf[j][sel]
    w[zero]=0
    wt.append(w)
   s0=sf[base,sel]
   s0[zero]=0
   V=new
   for it in range(25):
    f=V.ravel()
    W=np.zeros_like(V)
    W[:,1:]=sum(w*f.take(i)for w,i in zip(wt,ix))+s0
    dm=float((W-V).max())
    V=W
    if dm<tol/4:
     break
  for more in(1.1,2,4,16):
   U=np.ceil((np.maximum(V,0)+(gap*more+4/Z_GRID)*S)*Z_GRID).astype(np.int64)
   U[zero]=0
   U[:,0]=0
   check(int(U.max())<=32*Z_GRID,"DW: range")
   Z=src.copy()
   for j in range(4):
    Z+=self.gather(U,j)*coef[j]
   Y=(np.maximum.reduceat(Z,self.first,axis=1)+Z_GRID-1)//Z_GRID
   Y[zero]=0
   if bool((Y<=U[:,1:]).all()):
    return U,V
  raise RuntimeError(f"DW supersolution failed: {label}")
def adv_plane(rho,blk,label,m=8,R=10):
 """Upper bounds of the correlations C_opp, C_perp (walks that reach v in the plane without the deleted sites (0, -j), 0 <= j <= blk) and of A (as ray_upper)."""
 box=AdvBox(R,m)
 check(blk<R,"strictly interior deleted sites")
 w=np.array([up(x/3)for x,_ in rho]+[up(F(1,5)),0],dtype=np.int64)
 coef=[w[box.cl[:,j]]for j in range(4)]
 dead=[box.at(0,-j)for j in range(blk+1)]
 res={}
 for key,u,v,d in(("LR",(-1,0),(1,0),1),("LD",(-1,0),(0,1),1),("DL",(0,1),(-1,0),2)):
  res[key]=F(int(box.solve(coef,dead,(box.at(*v),Z_GRID),None,label)[box.at(*u),box.start[d]]),Z_GRID)
 co,cp=res["LR"],min(res["LD"],res["DL"])
 print(f"plane sums {label} (deleted 0..{blk}): C_opp<={float(co):.5f}, C_perp<={float(cp):.5f}, A_hi<={float(1 + (2 * cp + co) / 3):.5f}",flush=True)
 return co,cp,1+(2*cp+co)/3
def adv_kernels(R,m,q,rho,rho0,h,bins):
 """README DW5: for the four averaged kernels a list over l = -R..R of upper bounds of the marks, collected in bins (a, b) of displacements towards the face: b <= 0: the mass of a <= l <= b is booked at l = b; a > 0:"""
 box=AdvBox(R,m)
 st,cl,nx=box.st,box.cl,box.nx
 KG=1<<20
 post=[x/3 for x,_ in rho0]+[F(1,5),F(0)]
 pre=np.array([up(x/3)for x,_ in rho]+[up(F(1,5)),0],dtype=np.int64)
 # mark coefficients (README DW3): |rho_tau - rho_0| / 3 <= [ |1/5 - rho_0/3| |r_fg| + (rho_0/3)(|r_fo| + |r_go|) ] / (3 A_tau)
 check(all(x>=F(1,2)for x,_ in rho0),"rho_0")
 al=[max(r0/3-F(1,5),F(1,30))/(3*a)for(_,a),(r0,_)in zip(rho,rho0)]
 be=[r0/(9*a)for(_,a),(r0,_)in zip(rho,rho0)]
 back=np.array([0]+[D.index(p[1])for p,_ in box.states[1:]])[st]
 def coef_of(miss):
  K=np.zeros((len(st),4),dtype=np.int64)
  for e in range(4):
   tab=np.zeros((9,4),dtype=np.int64)
   for b in range(4):
    for c in range(7):
     s=sum(((be if e in(x,y)else al)[c])*(1 if x^y==1 else h)for x,y in combinations([z for z in range(4)if z not in(b,miss)],2))
     tab[c,b]=ceil(s*KG)
   K[:,e]=tab[cl[:,e],back]
  return K
 marks_c={g:coef_of(g)for g in range(5)}  # g: direction that leads to c (4: none)
 dead,v=[box.at(0,0)],box.at(1,0)
 coef1=[np.array([up(x)for x in post],dtype=np.int64)[cl[:,j]]for j in range(4)]
 P1=box.solve(coef1,dead,(v,Z_GRID),None,"completions")
 cpre=[pre[cl[:,j]]for j in range(4)]
 S=box.slack_direction(cpre,dead+[v],"slack")
 got,warm={},{}
 xs=np.repeat(np.arange(-R,R+1),box.n)
 ys=np.tile(np.arange(-R,R+1),box.n)
 for f in range(3):
  fx,fy=D[f]
  lam=[dx*fx+dy*fy for dx,dy in D]
  coefq=[np.array([up(x*q**-lam[j])for x in post],dtype=np.int64)[cl[:,j]]for j in range(4)]
  Pq=box.solve(coefq,dead,(v,up(q**fx)),None,"weighted completions")
  ell=xs*fx+ys*fy
  def sources(P,scale):
   """Marks at every position and row, units 1/Z_GRID^2 (P <= 2^31, step factor <= 2^27 on the grid Z_GRID, mark coefficient <= 2 on the grid KG)."""
   tot=np.zeros((box.n**2,len(st)),dtype=np.int64)
   for j in range(4):
    g=box.gather(P,j)
    sc=scale[j]
    for miss in range(5):
     sel=np.ones(box.n**2,dtype=bool)
     for d in range(4):
      sel[box.at(-D[d][0],-D[d][1])]=False
     if miss<4:
      sel=np.zeros(box.n**2,dtype=bool)
      sel[box.at(-D[miss][0],-D[miss][1])]=True
     k=-((-marks_c[miss][:,j]*sc)//KG)  # mark coefficient times q^-lam on the grid Z_GRID
     check(int(k.max())<=4*Z_GRID,"DW: mark range")
     tot[sel]+=k*g[sel]
   return tot
  S1=sources(P1,[Z_GRID]*4)
  Sq=sources(Pq,[up(q**-x)for x in lam])
  for a,b in bins:
   src=np.where(((ell>=a)&(ell<=b))[:,None],S1 if b<=0 else Sq,0)
   U,warm[a]=box.solve_near(cpre,dead+[v],src,S,f"marks {f} {a}..{b}",2e-5,warm.get(a))
   fac=F(1)if b<=0 else q**-a
   for typ,pos,d in(("opp",(-1,0),1),("per",(0,1),2),("pes",(0,-1),3)):
    got[typ,f,a]=F(int(U[box.at(*pos),box.start[d]]),Z_GRID)*fac/(1 if typ=="opp" else h)
 place=[b if b<=0 else a for a,b in bins]
 check(bins[0][0]==-R and bins[-1][1]==R and all(x[1]+1==y[0]for x,y in pairwise(bins))and(0 in place),"DW: bins")
 def kern(*pairs):
  k=[F(0)]*(2*R+1)
  for(a,_),p in zip(bins,place):
   k[p+R]=sum(got[t,f,a]for t,f in pairs)/len(pairs)
  return k
 return[kern(("opp",0),("opp",1)),kern(("opp",2)),kern(("per",0),("per",2)),kern(("per",1),("pes",2))]
def response_profile(kernels,outs,R,q,qt,terms,label,target,low,X1=60,s=F(11,10)):
 """Function f on the integers (rational) with README RP1 (i), (i'), (ii), (iii): f(x) = 18/25 for x <= 0, table up to X1, f(x) = f(X1) qt^(X1 - x) beyond. terms(x0):"""
 G=10**24
 check(1<s<qt<=q,"RP: ratios")
 N=X1+R+1
 ku=[[F(ceil(x*G),G)for x in k]for k in kernels]
 # README RP2: s^-n <= q^-n + phi q^n for all n >= 0 (n > 200: s^-n q^-n < phi)
 phi=F(ceil(max((s**-n-q**-n)*q**-n for n in range(1,201))*10**6),10**6)
 check((s*q)**-201<phi,"RP: phi")
 ou=[F(ceil((a+phi*b)*G),G)for a,b in outs]
 kf,of,qf=np.array([[float(x)for x in k]for k in ku]),[float(o)for o in ou],float(qt)
 off=R+2
 best=None
 for x0 in range(4,14):
  bf=[sum(float(c)*float(t)**-x for c,t in terms(x0))for x in range(N+1)]
  f=np.array([0.72 if x<=0 else(float(low)if x<x0 else float(low)*qf**(x0-1-x))for x in range(-off,N+R+1)])
  for i in range(off+1,off+x0):
   f[i]=max(f[i],f[i-1]/qf)
  for _ in range(3000):
   g=f.copy()
   for x in range(x0,X1+1):
    i=off+x
    win=f[i-R:i+R+1][::-1]
    g[i]=max(max((float(k@win)+bf[x])/(1-o)for k,o in zip(kf,of))*(1+1e-9),g[i-1]/qf)
   g[off+X1+1:]=g[off+X1]*qf**-np.arange(1.0,len(g)-off-X1)
   if not float(g.max())<1e3:
    break
   done=float(np.abs(g/f-1).max())<1e-11
   f=g
   if done:
    val=f[off+target]
    if best is None or val<best[0]:
     best=(val,x0,f)
    break
 if best is None:
  return None
 _,x0,f=best
 tab=[F(18,25)]+[F(ceil(f[off+x]*(1+1e-7)*G),G)for x in range(1,X1+1)]
 for x in range(1,X1+1):  # (i): ratio at most qt
  tab[x]=max(tab[x],F(ceil(tab[x-1]/qt*G),G))
 def prof(x):
  return tab[0]if x<=0 else(tab[x]if x<=X1 else tab[X1]*qt**(X1-x))
 tt=terms(x0)
 check(all(tau>qt for _,tau in tt),"RP: bd / f decreases")
 check(sum(k[l+R]*qt**l for k in ku[:1]for l in range(-R,R+1))+ou[0]<1,"RP: kernel below 1")
 check(all(tab[x]<=tab[x-1]<=qt*tab[x]for x in range(1,X1+1)),"RP1 (i)")
 check(all(tab[x]>=s*tab[x+1]for x in range(x0,X1)),"RP1 (i')")
 check(all(tab[x]>=low for x in range(1,x0))and x0>=4,"RP1 (ii)")
 for x in range(x0,N+1):
  bd=sum(c*tau**(-x)for c,tau in tt)
  for k,o in zip(ku,ou):
   check(bd+sum(k[l+R]*prof(x-l)for l in range(-R,R+1))+o*prof(x)<=prof(x),f"RP1 (iii) at x = {x}")
 print(f"response profile {label}: ratio {qt}, x0 = {x0}, sum k ratio^l = {[round(float(sum(k[l + R] * qt**l for l in range(-R, R + 1))), 4) for k in ku]}, O = {[round(float(o), 4) for o in ou]}, " f"phi = {float(phi):.4f}, values at 1, 4, 6, 8, 10, 15, 20, 30, 40: {[float('%.3g' % prof(x)) for x in (1, 4, 6, 8, 10, 15, 20, 30, 40)]}",flush=True)
 return prof,x0
def ray_upper(ws,wt,k_del,m=8,r_box=10,label=""):
 """Exact int64 clipped walk upper bound on C_LR and C_LD with {(0, -j) : 0 <= j <= k_del} deleted."""
 check(r_box>=2,"ray_upper r_box >= 2")
 paths,start,succ,kind=histories(m)
 points,idx,dest,wall,_=boxes(r_box)
 nt,ns=len(points),len(paths)
 k_eff=min(k_del,r_box-1)
 blk_pts=[(0,-j)for j in range(0,k_eff+1)]
 check(all(abs(px)<r_box and abs(py)<r_box for px,py in blk_pts),"strictly interior ray blk")
 blk=[idx[pt]for pt in blk_pts]
 w=[ws,wt,F(1,5),F(0)]
 layers=[]
 for j in range(4):
  aa=np.array([up(val)for val in w],dtype=np.int64)[kind[:,j]]
  check(0<=int(aa.min())and int(aa.max())<=Z_GRID,"ray aa")
  layers.append((dest[j,:,None],succ[:,j],wall[j],aa))
 res={}
 for key,u_pt,v_pt,st_dir in(("LR",(-1,0),(1,0),1),("LD",(-1,0),(0,1),1),("DL",(0,1),(-1,0),2)):
  p=solve_supersol_p(nt,ns,layers,blk,idx[v_pt],Z_GRID)
  res[key]=F(int(p[idx[u_pt],start[st_dir]]),Z_GRID)
 c_opp=res["LR"]
 c_perp=min(res["LD"],res["DL"])
 a_hi=1+(2*c_perp+c_opp)/3
 print(f"ray_upper {label} (k_del={k_del}, blk=0..{k_eff}, r_box={r_box}): C_opp<={float(c_opp):.5f}, C_perp<={float(c_perp):.5f}, A_hi<={float(a_hi):.5f}",flush=True)
 return c_opp,c_perp,a_hi
 # 7. Exact lower-bound assembly (all heights H >= 1, Passes 1-5, Base 2x2)
# ---- exact polynomials in three variables: {exponents: coefficient} ----
def _pmul(p,q):
 r={}
 for e1,c1 in p.items():
  for e2,c2 in q.items():
   e=tuple(a+b for a,b in zip(e1,e2))
   r[e]=r.get(e,0)+c1*c2
 return{e:c for e,c in r.items()if c!=0}
def _padd(*ps):
 r={}
 for p in ps:
  for e,c in p.items():
   r[e]=r.get(e,0)+c
 return{e:c for e,c in r.items()if c!=0}
def _pconst(c):
 return{(0,0,0):F(c)}
def _pvar(i,c=1):
 e=[0,0,0]
 e[i]=1
 return{tuple(e):F(c)}
 # ---- NEW GRAM / NEW DENSITY (README sections G, D): width-1 bridges of length H <= 6 across.
def _bern27(poly,den):
 """Bernstein coefficients on [-1,1]^3 (degree 2 per variable) times den, as a list of 27 integers (index 9 i + 3 j + k)."""
 check(all(d<=2 for e in poly for d in e),"gram: degree <= 2 per variable")
 # x^d in the Bernstein basis of [-1,1], degree 2: 1 -> (1,1,1), x -> (-1,0,1), x^2 -> (1,-1,1)
 M=((1,1,1),(-1,0,1),(1,-1,1))
 out=[]
 for i,j,k in product(range(3),repeat=3):
  c=sum(cf*M[e[0]][i]*M[e[1]][j]*M[e[2]][k]for e,cf in poly.items())*den
  check(F(c).denominator==1,"gram: common denominator")
  out.append(int(c))
 return out
def _split27(b,axis):
 """de Casteljau at the midpoint along one axis; both halves scaled by 4."""
 st=(9,3,1)[axis]
 lo,hi=[0]*27,[0]*27
 for i in range(27):
  if(i//st)%3==0:
   p,q,r=b[i],b[i+st],b[i+2*st]
   m=p+2*q+r
   lo[i],lo[i+st],lo[i+2*st]=4*p,2*(p+q),m
   hi[i],hi[i+st],hi[i+2*st]=m,2*(q+r),4*r
 return lo,hi
def _bisect27(polys,den,accept,max_depth,what):
 """polys[0] = det Gram. Bisect until accept(coefficients, box, 4^depth * den) or det < 0 on the box. Returns the number of boxes."""
 stack=[([_bern27(p,den)for p in polys],((F(-1),F(1)),)*3,0)]
 count=0
 while stack:
  co,box,depth=stack.pop()
  count+=1
  if max(co[0])<0 or accept(co[1:],box,den*4**depth):
   continue
  check(depth<max_depth,what+": bisection depth exceeded")
  ax=depth%3
  lo,hi=box[ax]
  mid=(lo+hi)/2
  halves=[_split27(c,ax)for c in co]
  for s,half in((0,(lo,mid)),(1,(mid,hi))):
   nb=list(box)
   nb[ax]=half
   stack.append(([h[s]for h in halves],tuple(nb),depth+1))
 return count
def _gram_det():
 x,u,v=_pvar(0),_pvar(1),_pvar(2)
 return _padd(_pconst(1),_pmul(_pconst(2),_pmul(_pmul(x,u),v)),_pmul(_pconst(-1),_padd(_pmul(x,x),_pmul(u,u),_pmul(v,v))))
def _gram_g0(ra,rc):
 return _padd(_pconst(1),_pvar(0,F(ra)*rc/3),_pvar(1,F(ra)/3),_pvar(2,F(rc)/3))
def _gram_L(ra,rc):
 """L = g0^2 - |g|^2 for |a| = ra, |c| = rc, |p| = 1: g = (1/3 + c.p/15) a + (1/3 + a.p/15) c + (1/3 + a.c/15) p."""
 X,U,V=_pvar(0,F(ra)*rc),_pvar(1,F(ra)),_pvar(2,F(rc))
 ka,kc,kp=(_padd(_pconst(F(1,3)),_pmul(_pconst(F(1,15)),q))for q in(V,U,X))
 g0=_gram_g0(ra,rc)
 g2=_padd(_pmul(_pconst(F(ra)**2),_pmul(ka,ka)),_pmul(_pconst(F(rc)**2),_pmul(kc,kc)),_pmul(kp,kp),_pmul(_pconst(2),_padd(_pmul(_pmul(ka,kc),X),_pmul(_pmul(ka,kp),U),_pmul(_pmul(kc,kp),V))))
 return _padd(_pmul(g0,g0),_pmul(_pconst(-1),g2))
def gram_end(q_end,max_depth=60):
 """(G2) sqrt(E(u) E(v)) <= q_end * L(x,u,v) for all unit a, c, p; E(u) = |Phi(a,a)|^2 = ((4 + 2u)/3)^2 + |((10 + 2u) a + 6 p)/15|^2. Decided through 2 sqrt(E E') <= k E + E'/k with a rational k > 0 chosen per box."""
 def E(i):
  h0=_padd(_pconst(F(4,3)),_pvar(i,F(2,3)))
  ha=_padd(_pconst(F(2,3)),_pvar(i,F(2,15)))
  return _padd(_pmul(h0,h0),_pmul(ha,ha),_pconst(F(4,25)),_pmul(_pconst(F(4,5)),_pmul(ha,_pvar(i))))
 q_end=F(q_end)
 qn,qd=q_end.numerator,q_end.denominator
 def accept(co,box,scale):
  L,Eu,Ev=co
  k=max(1,round(math.sqrt(Ev[13]/Eu[13])*256))  # float proposal of k = k/256 (13 = middle coefficient); any k > 0 is valid
  # 2 q L - (k/256) Eu - (256/k) Ev >= 0, times 256 k qd
  cl,cu,cv=2*qn*256*k,k*k*qd,65536*qd
  return all(cl*l>=cu*a+cv*b for l,a,b in zip(L,Eu,Ev))
 return _bisect27([_gram_det(),_gram_L(1,1),E(1),E(2)],900,accept,max_depth,"gram_end")
def dens_end(q_d,r,max_depth=60):
 """(D6) N_r(u) N_1(v) <= q_d sqrt(L(x,u,v)) for all unit a, a', p;"""
 q2=F(q_d)**2
 def h_bern(t,lo,hi):
  s0=F(max(1,round(math.sqrt(2+float(lo+hi))*1024)),1024)  # float proposal; any s0 > 0 is valid
  def pq(u):  # the two affine functions of u whose squares sum to h_t
   sb=(1+u)/s0+s0/2
   return 1+(u+t*sb)/3,sb/3+t*(6+2*u)/15
  (p0,q0),(p1,q1)=pq(lo),pq(hi)
  return p0*p0+q0*q0,p0*p1+q0*q1,p1*p1+q1*q1  # Bernstein coefficients of p^2 + q^2 on [lo, hi]
 def accept(co,box,scale):
  L=co[0]
  hu,hv=h_bern(F(r),*box[1]),h_bern(F(1),*box[2])
  for j in range(3):
   for k in range(3):
    if q2*min(L[3*j+k],L[9+3*j+k],L[18+3*j+k])<hu[j]*hv[k]*scale:
     return False
  return True
 return _bisect27([_gram_det(),_gram_L(1,1)],900,accept,max_depth,"dens_end")
def lorentz_end(m2,r,max_depth=60):
 """(D6) L >= m2 for |b| = r, |b'| = |p| = 1."""
 m2=F(m2)
 den=900*F(r).denominator**4
 def accept(co,box,scale):
  return min(co[0])*m2.denominator>=m2.numerator*scale
 return _bisect27([_gram_det(),_gram_L(r,1)],den,accept,max_depth,"lorentz_end")
def _poly_pos(c,max_depth=40):
 """Exact proof that the polynomial sum c[i] x^i is > 0 on [-1, 1] (Bernstein coefficients with bisection)."""
 n=len(c)-1
 s=[sum(c[i]*comb(i,j)*(-1)**(i-j)*2**j for i in range(j,n+1))for j in range(n+1)]  # x = 2t - 1
 b=[sum(s[j]*F(comb(i,j),comb(n,j))for j in range(i+1))for i in range(n+1)]
 stack=[(b,0)]
 while stack:
  b,d=stack.pop()
  if min(b)>0:
   continue
  if d>=max_depth or b[0]<=0 or b[-1]<=0:
   return False
  left,right,row=[],[],b
  while row:
   left.append(row[0])
   right.append(row[-1])
   row=[(p+q)/2 for p,q in zip(row,row[1:])]
  stack+=[(left,d+1),(right[::-1],d+1)]
 return True
def lorentz_mid(kappa,r):
 """(D5) T J T - kappa J >= 0 (J = diag(1,-1,-1,-1)) for T = T(b, b'), |b| = r, |b'| = 1, all x = cos(b, b'). Coordinates (t, xi, eta) for the vector (t, xi al + eta b'), al = b/r: the 3 x 3 form has polynomial entries in x;"""
 r,kappa=F(r),F(kappa)
 check(kappa>(F(1,3)+r/15)**2,"lorentz_mid: orthogonal direction")
 mul=lambda p,q:[sum(p[i]*q[k-i]for i in range(len(p))if 0<=k-i<len(q))for k in range(len(p)+len(q)-1)]
 def add(*ps):
  return[sum(p[i]for p in ps if i<len(p))for i in range(max(map(len,ps)))]
 scal=lambda c,p:[c*z for z in p]
 X,m=[F(0),F(1)],[F(1,3),r/15]
 # rows: t', xi', eta' as linear forms in (t, xi, eta) with coefficients in Q[x]
 tt=[[F(1),r/3],[r/3,F(1,3)],[F(1,3),r/3]]
 xx=[[r/3],add(m,[F(0),r/15]),[r/15]]
 ee=[[F(1,3)],[r/15],add(m,[F(0),r/15])]
 J=[[[F(1)],[F(0)],[F(0)]],[[F(0)],[F(-1)],scal(-1,X)],[[F(0)],scal(-1,X),[F(-1)]]]
 A=[[add(mul(tt[i],tt[j]),scal(-1,mul(xx[i],xx[j])),scal(-1,mul(ee[i],ee[j])),scal(-1,mul(X,add(mul(xx[i],ee[j]),mul(ee[i],xx[j])))),scal(-kappa,J[i][j]))for j in range(3)]for i in range(3)]
 d2=lambda i,j,k,l:add(mul(A[i][k],A[j][l]),scal(-1,mul(A[i][l],A[j][k])))
 m1,m2=A[0][0],d2(0,1,0,1)
 m3=add(mul(A[0][0],d2(1,2,1,2)),scal(-1,mul(A[0][1],d2(1,2,0,2))),mul(A[0][2],d2(1,2,0,1)))
 # divide m3 by 1 - x^2: q_k = m3_k + q_{k-2}
 q=[]
 for k in range(len(m3)):
  q.append(m3[k]+(q[k-2]if k>=2 else 0))
 check(q[-1]==0 and q[-2]==0,"lorentz_mid: 1 - x^2 divides the determinant")
 q=q[:-2]
 return _poly_pos(m1)and _poly_pos(m2)and _poly_pos(q)
# ---- NEW BASE (README section B'): 2 x 2 rectangles through "diagonal site -> path of three -> edge". Exact arithmetic only. ----
def gram_single_sharp(sig,max_depth=60):
 """(G3) sup of K(a,a) K(c,c)/K(a,c)^2 <= sig^2 for one site with facing legs a, c and pins p (|p| = 1), q (|q| <= 1), jointly. With Phi as in (G2) K(a,c) = <Phi(a,c), (1,q)>."""
 sig=F(sig)
 x,u,v=_pvar(0),_pvar(1),_pvar(2)
 cst=_pconst
 third=lambda q:_padd(cst(F(1,3)),_pmul(cst(F(1,15)),q))
 # 4-vectors (time; coefficients of a, c, p)
 AC=(_gram_g0(1,1),(third(v),third(u),third(x)))
 AA=(_padd(cst(F(4,3)),_pvar(1,F(2,3))),(_padd(cst(F(2,3)),_pvar(1,F(2,15))),{},cst(F(2,5))))
 CC=(_padd(cst(F(4,3)),_pvar(2,F(2,3))),({},_padd(cst(F(2,3)),_pvar(2,F(2,15))),cst(F(2,5))))
 gram=((cst(1),x,u),(x,cst(1),v),(u,v,cst(1)))
 def lor(P,Q):
  sp=_padd(*[_pmul(_pmul(P[1][i],Q[1][j]),gram[i][j])for i in range(3)for j in range(3)])
  return _padd(_pmul(P[0],Q[0]),_pmul(cst(-1),sp))
 polys=[_gram_det(),AC[0],AA[0],CC[0],lor(AC,AC),lor(AA,AA),lor(CC,CC),lor(AC,AA),lor(AC,CC),lor(AA,CC)]
 sn,sd=sig.numerator,sig.denominator
 def accept(co,box,scale):
  t1,t2,t3,q1,q2,q3,q12,q13,q23=co
  c=13  # middle Bernstein coefficient: float proposal of k only
  f=[z[c]/scale for z in co]
  s=float(sig)
  best=None
  for e in range(-24,25):
   k=2.0**(e/8)
   w0=2*s*f[0]-k*f[1]-f[2]/k
   n2=4*s*s*f[3]+k*k*f[4]+f[5]/k**2-4*s*k*f[6]-4*s/k*f[7]+2*f[8]
   val=w0-math.sqrt(max(w0*w0-n2,0.0))
   if best is None or val>best[0]:
    best=(val,k)
  lo_k,hi_k=best[1]/2**0.125,best[1]*2**0.125
  for _ in range(12):
   cand=[]
   for i in range(1,3):
    k=lo_k+(hi_k-lo_k)*i/3
    w0=2*s*f[0]-k*f[1]-f[2]/k
    n2=4*s*s*f[3]+k*k*f[4]+f[5]/k**2-4*s*k*f[6]-4*s/k*f[7]+2*f[8]
    cand.append((w0-math.sqrt(max(w0*w0-n2,0.0)),k))
   if cand[0][0]>cand[1][0]:
    hi_k=cand[1][1]
   else:
    lo_k=cand[0][1]
  K,D=max(1,round((lo_k+hi_k)/2*1024)),1024  # k = K/D
  # W0 times sd K D; Lorentz norm times (sd K D)^2
  a,b,d=2*sn*K*D,sd*K*K,sd*D*D
  if any(a*p-b*q-d*r<0 for p,q,r in zip(t1,t2,t3)):
   return False
  aa,bb,dd,ab,ad,bd=a*a,b*b,d*d,2*a*b,2*a*d,2*b*d
  return all(aa*p+bb*q+dd*r-ab*w-ad*y+bd*z>=0 for p,q,r,w,y,z in zip(q1,q2,q3,q12,q13,q23))
 return _bisect27(polys,900,accept,max_depth,"gram_single_sharp")
def edge_theta(theta2,pins,max_depth=40):
 """(B'1) For nu(n) ~ prod_{i <= pins} (1 + n.v_i) (unit v_i, pins <= 3), m = mean, C = covariance: C <= theta2 (1 - |m|^2)(I - m m^T)."""
 th=F(theta2)
 one=_pconst(1)
 cs={(0,1):_pvar(0),(0,2):_pvar(1),(1,2):_pvar(2)}
 G=[[one if i==j else cs[min(i,j),max(i,j)]for j in range(pins)]for i in range(pins)]
 sc=lambda c,p:{e:c*z for e,z in p.items()}
 mul,add=_pmul,_padd
 pairs=[(i,j)for i in range(pins)for j in range(i+1,pins)]
 s2=add({},*[G[i][j]for i,j in pairs])
 z=add(one,sc(F(1,3),s2))
 k=[add(_pconst(F(1,3)),*[sc(F(1,15),G[i][j])for i,j in pairs if l not in(i,j)])for l in range(pins)]
 al_M=add(_pconst(F(1,3)),sc(F(1,15),s2))
 z2=mul(z,z)
 g2=add({},*[mul(mul(k[i],k[j]),G[i][j])for i in range(pins)for j in range(pins)])
 L=add(z2,sc(-1,g2))
 al=add(sc(th,mul(L,z2)),sc(-1,mul(mul(z2,z),al_M)))
 cgg=add(z2,sc(-th,L))  # coefficient of g g^T
 B=[[add(mul(cgg,mul(k[i],k[j])),sc(-F(1,15),mul(z2,z))if i!=j else{})for j in range(pins)]for i in range(pins)]
 Y=[[add({},*[mul(B[i][l],G[l][j])for l in range(pins)])for j in range(pins)]for i in range(pins)]
 t1=add({},*[Y[i][i]for i in range(pins)])
 t2=add({},*[add(mul(Y[i][i],Y[j][j]),sc(-1,mul(Y[i][j],Y[j][i])))for i,j in pairs])
 t3={}
 if pins==3:
  t3=add(mul(Y[0][0],add(mul(Y[1][1],Y[2][2]),sc(-1,mul(Y[1][2],Y[2][1])))),sc(-1,mul(Y[0][1],add(mul(Y[1][0],Y[2][2]),sc(-1,mul(Y[1][2],Y[2][0]))))),mul(Y[0][2],add(mul(Y[1][0],Y[2][1]),sc(-1,mul(Y[1][1],Y[2][0])))))
 a2=mul(al,al)
 e1=add(sc(3,al),t1)
 e2=add(sc(3,a2),sc(2,mul(al,t1)),t2)
 e3=add(mul(a2,al),mul(a2,t1),mul(al,t2),t3)
 det=_gram_det()if pins==3 else one
 out=[]
 for e in(e1,e2,e3):
  out.append(_nonneg_cube(e,det,max_depth,f"edge_theta pins={pins}"))
 return out
def _tensor_bern(poly):
 """Integer Bernstein tensor (numpy object array) of poly on [-1,1]^3, up to a positive factor."""
 deg=tuple(max((e[i]for e in poly),default=0)for i in range(3))
 den=lcm(*(c.denominator for c in map(F,poly.values())))if poly else 1
 T=np.zeros(tuple(d+1 for d in deg),dtype=object)
 for e,c in poly.items():
  T[e]=int(F(c)*den)
 for ax in range(3):
  n=deg[ax]
  s=[[comb(i,j)*(-1)**(i-j)*2**j for i in range(n+1)]for j in range(n+1)]  # x^i = (2t - 1)^i
  nf=lcm(*(comb(n,j)for j in range(n+1)))
  b=[[comb(i,j)*nf//comb(n,j)if j<=i else 0 for j in range(n+1)]for i in range(n+1)]
  mat=np.array([[sum(b[i][j]*s[j][l]for j in range(n+1))for l in range(n+1)]for i in range(n+1)],dtype=object)
  T=np.moveaxis(np.tensordot(mat,T,axes=(1,ax)),0,ax)
 return T
def _tensor_split(T,ax):
 n=T.shape[ax]-1
 A=np.moveaxis(T,ax,0)
 lo,hi,row=[],[],A
 for i in range(n+1):
  lo.append(row[0]*2**(n-i))
  hi.append(row[-1]*2**(n-i))
  row=row[:-1]+row[1:]
 return np.moveaxis(np.array(lo,dtype=object),0,ax),np.moveaxis(np.array(hi[::-1],dtype=object),0,ax)
def _nonneg_cube(poly,det,max_depth,what):
 """Exact: poly >= 0 at every point of [-1,1]^3 with det >= 0 (Bernstein coefficients, bisection along the longest side)."""
 stack=[(_tensor_bern(poly),_tensor_bern(det),0)]
 count=0
 while stack:
  T,Dt,d=stack.pop()
  count+=1
  if T.min()>=0 or Dt.max()<0:
   continue
  check(d<max_depth,what+": bisection depth exceeded")
  ax=d%3
  a,b=_tensor_split(T,ax)
  c,e=_tensor_split(Dt,ax)if Dt.shape[ax]>1 else(Dt,Dt)
  stack+=[(a,c,d+1),(b,e,d+1)]
 return count
def last_row_cross_ratio(mu,s):
 """NEW LAST ROW (README section E2): log cross ratio of g(l, r) = 1 + (l.r + q.l + q.r)/3 over |l|, |r| <= mu, |q| <= 1 is <= 2 log s if s (1 - mu^2/3) - (1 + mu^2/3) >= (s - 1)^2/(6 s)."""
 mu,s=F(mu),F(s)
 check(0<mu<1<s,"last row: range")
 check(s*(1-mu*mu/3)-(1+mu*mu/3)>=(s-1)**2/(6*s),"last row: cross ratio")
 return 2*certify_log_ratio(s,1)
# DEPTH TABLES (README section TB): bounds U_k(a, b) >= |C^tau - C^0| for the six kinds k of pairs of neighbours of a centre with least depths a, b
UG,DM=1<<30,42  # unit of the tables; largest depth in the tables, it stands for all depths >= DM
SUMS=(35,35),(35,62),(62,62)  # T0, T1, T2: least sum of the depths of opposite faces (vertical, horizontal)
QB,B0,DEEP=F(13,10),38,33  # A(a) + B(a) QB^(B0 - b) for b >= B0, own cells for the rows a = 21 .. DEEP
SW,MIR_N,MIR_E=[1,0,2,4,3,5],[0,1,3,2,5,4],[0,1,4,5,2,3]  # kinds EW NS EN ES WN WS after exchange of the axes, N <-> S, E <-> W
HALF={8:14,10:16,12:18,16:20,20:22,24:24,28:26}  # half side of the box by the least depth
INF=10**6
def _steps(*starts,end=INF):
 """(a, last depth of the step) for consecutive steps"""
 return list(zip(starts,[x-1 for x in starts[1:]]+[end]))
# cells (table, first and last vertical depth, first and last horizontal depth); T3 = A, T4 = B
_C=_steps(9,10,11,12,13,14,16,18,21)
CELLS=([(0,*a,*b)for a in _C[:-1]for b in _C[:-1]if a<=b]+[(0,a,h if a<18 else INF,21,INF)for a,h in _C[:-1]]+[(1,*a,*b)for a in _steps(*range(9,21),22)for b in((21,24),(25,29))]+[(1,*a,30,INF)for a in _steps(*range(9,25),26,28)]+[(2,a,a,*b)for a in range(9,21)for b in((21,24),(25,29),(30,INF))]+[(2,*a,25,29)for a in((21,22),(23,24),(25,29))]+[(2,*a,30,INF)for a in _steps(21,23,25,27,30)]+[(t,*a,B0,INF)for a in _steps(*range(21,DEEP+1))for t in(3,4)])
# proposals from a float fixed point, one row per cell: exponent and six mantissas; every value is checked below
TABLE="""
15 6809 6809 10935 10935 10935 10935
15 6213 6213 10339 10339 10339 10339
15 5805 5805 9931 9931 9931 9931
15 5523 5523 9649 9649 9649 9649
15 5327 5327 9453 9453 9453 9453
15 5190 5190 9316 9275 9316 9316
15 5033 5033 9159 8012 9159 9159
15 4949 4949 9074 7350 9074 9074
15 5670 5670 9796 9796 9796 9796
15 5304 5304 9429 9429 9429 9429
15 5054 5054 9180 9180 9180 8383
15 4882 4882 9008 7950 9008 7416
15 4764 4764 8890 6966 8890 6823
15 4630 4630 8756 5754 8756 6079
15 4559 4559 8558 4942 8559 5613
15 4970 4970 9095 9095 9095 7764
15 4745 4745 8871 7912 8588 6516
15 4592 4592 8718 6580 7832 5599
15 4488 4488 8614 5588 7383 5086
14 8745 8684 14969 8725 13851 8921
14 8379 7679 13153 7189 13125 8200
15 4539 4539 8665 6618 6618 4775
14 8802 8802 16245 10646 11814 8005
14 8033 7749 13951 8669 10999 7210
14 6809 6459 11360 6579 10281 6393
14 5927 5597 9659 5271 9643 5863
14 7374 7374 13447 9190 9190 6420
14 6292 6174 11163 7283 8455 5723
14 5156 4977 8714 5326 7707 5006
13 8784 8435 14316 8316 14294 9106
14 5151 5151 9087 6602 6602 4832
13 8197 8072 13623 9457 11801 8376
13 6855 6714 10848 7279 10835 7592
13 6181 6181 9767 8217 8217 7072
12 10074 10018 14888 12399 14880 12704
12 8055 8055 11146 11142 11142 11144
15 4816 4816 8942 6497 8942 8223
14 8901 8901 15539 8414 15544 9840
14 7217 6560 11654 5923 11628 6930
13 9506 9017 16242 8149 16211 9272
13 6847 6593 11667 6273 11646 7035
13 5212 5112 8591 5422 8578 5771
12 7316 7288 11253 8977 11251 9391
12 5766 5772 8056 8056 8222 8221
15 4773 4773 8898 6087 8898 7329
15 4731 4731 8857 5577 8857 7028
14 8830 8170 14914 7770 14010 8261
14 8709 7577 13890 6728 13570 7671
14 6360 5814 11139 5397 9992 5478
14 5786 5193 9875 4419 9472 4929
13 8089 7734 15443 7296 13105 6751
13 7003 6536 12830 5541 11992 5754
13 5605 5454 11013 5483 8860 4721
13 4584 4330 8564 3821 7771 3789
12 8081 7982 15688 9041 12162 6925
12 6143 5865 11570 5556 10124 5202
12 6067 6151 11585 7394 8627 5468
11 8633 8341 16114 8805 13517 7683
12 4959 5079 9275 6885 6403 4735
11 6421 6317 11709 7677 9312 6280
11 8849 9154 15158 13783 10420 9359
11 5539 5513 9095 7830 7115 6177
11 7940 8186 13221 13221 8744 8744
10 9576 9567 14944 14944 11322 11322
11 6679 6893 11244 11244 7301 7301
10 7727 7699 12426 12426 8943 8943
11 5864 6105 10169 10168 6229 6229
10 6275 6258 10285 10285 7175 7175
10 9262 9529 16025 16033 9905 9909
9 9520 9513 16265 16265 10555 10555
15 4716 4716 8841 5381 8841 6999
14 8542 7401 13506 6336 13511 7581
14 5603 5007 9440 4037 9377 4814
13 6646 6164 11908 4834 11762 5524
12 8490 7950 15339 6350 15048 7127
12 5509 5206 9908 4374 9634 4766
11 7434 7109 13095 6546 12583 6847
11 5299 5153 8919 5509 8438 5483
10 8888 8758 13443 11288 12564 10752
10 7474 7397 10587 10587 9773 9773
10 5763 5693 8265 8265 7506 7506
9 8921 8807 13045 13045 11657 11657
9 7175 7134 10649 10649 9405 9405
9 6052 6006 9192 9192 7823 7822
8 10170 10144 15357 15357 13232 13232
8 9016 9072 13825 13825 11675 11675
8 8100 8243 12686 12686 10415 10415
8 7777 7946 12268 12268 9949 9949
15 4759 4759 8885 6043 8885 7281
15 4718 4718 8844 5527 8844 6978
15 4703 4703 8828 5332 8828 6950
14 8803 8093 14826 7702 13918 8182
14 8638 7502 13799 6645 13481 7589
14 8471 7328 13418 6252 13423 7501
14 6298 5743 11063 5334 9902 5405
14 5719 5120 9786 4340 9381 4852
14 5536 4935 9350 3956 9287 4739
13 7980 7600 15321 7171 12940 6610
13 6879 6392 12665 5377 11822 5602
13 6522 6022 11739 4666 11595 5375
13 5492 5315 10903 5333 8703 4557
13 4454 4179 8405 3627 7606 3612
12 8230 7650 15011 5955 14723 6784
12 7811 7659 15488 8624 11834 6481
12 5838 5514 11240 5040 9777 4741
12 5208 4861 9564 3861 9293 4325
12 5696 5728 11362 6745 8239 4801
11 7832 7444 15339 7305 12709 6377
11 6656 6238 12294 5101 11790 5597
12 4353 4441 8918 5761 5853 3626
11 5226 5053 10655 5391 8219 4259
10 8307 7892 15671 6759 14736 7082
11 6905 7162 14081 9686 8816 5876
10 7532 7348 15446 8611 11179 6219
10 5542 5299 10453 4844 9600 4900
11 5802 6063 12020 8743 6932 4931
10 5668 5585 11551 7103 7906 4771
9 7687 7398 14441 7298 12915 7106
11 4907 5180 10181 7634 5728 4217
10 4483 4451 9105 6075 5847 3851
9 5580 5411 10429 5775 9052 5423
11 4043 4283 9062 5216 4898 3710
9 7361 7439 14788 10890 9021 6434
8 8370 8210 15485 9500 13135 8602
9 6294 6417 12197 10151 7357 5624
9 4849 5084 9943 8069 5517 4206
9 3512 3478 8253 4206 4206 3092
8 6766 6710 12087 8521 10129 7307
8 4902 4893 8874 6493 7135 5426
7 7446 7335 13383 10136 10612 8279
7 6084 5937 9790 9307 8472 7203
6 9494 9494 16380 12851 12851 11726
7 7147 6632 13685 4586 13685 5493
6 8247 8499 15146 14643 8933 8478
6 8530 7997 16372 5468 16372 6587
6 7976 8252 15007 13665 8827 8063
6 5104 4739 9641 3266 9641 3939
6 7676 7912 14758 13085 8540 7542
5 5971 5542 11321 3803 11321 4570
6 7127 7389 13827 11668 8181 6999
4 7124 6605 13430 4572 13430 5483
6 6720 6961 13300 11105 7610 6413
3 8549 7919 15992 5572 15992 6648
6 6143 6384 11887 10073 7041 6052
3 5209 4826 9620 3483 9620 4128
6 5804 6014 11298 9698 6512 5704
2 6260 5814 11457 4427 11457 5123
6 5429 5625 10232 9272 6014 5428
1 8147 7622 14179 6678 14179 7373
6 5078 5235 9773 8265 5734 5027
1 5935 5605 9321 6113 9321 6354
6 4921 5059 9450 8258 5361 4813
0 10539 10143 13845 13845 13845 13845
6 4798 4895 8405 8704 5047 5023
0 7604 7351 9894 9894 9894 9894
6 4563 4659 7982 8359 4793 4811
0 5535 5393 7245 7245 7245 7245
6 4453 4555 7797 8205 4689 4721
"""
class DepthTables:
 """Proof of the tables (README TB2 - TB5): for every cell the walk expansion in a box whose edge stops the walks, with the tables themselves at the marks."""
 def __init__(self,t0,d0,co,cp,rho_free,fo,fp,dirs):
  self.states,start,st,nx,cl,first=adv_states(4)
  ns,nr=self.ns,self.nr=len(self.states),len(st)
  self.e4=[D.index(z)for z in((1,0),(-1,0),(0,1),(0,-1))]
  E,W,N,S=self.e4
  self.t0,self.d0,self.co,self.cp,self.free=t0,d0,co,cp,rho_free
  w0=self.w0=np.array([up(x/3)for x,_ in rho_free]+[up(F(1,5)),0],dtype=np.int64)
  # completions: free walks from a position to the neighbour v of the centre, not through the centre
  self.br,self.ends=26,(E,N,S)
  big=AdvBox(self.br,4)
  n=big.n
  comp={v:big.solve([w0[cl[:,e]]for e in range(4)],[big.at(0,0)],(big.at(*D[v]),Z_GRID),None,"completions").T.reshape(ns,n,n)for v in self.ends}
  # states sorted by the number of rows; the j-th rows of all states are added at once; equal products are formed once
  cnt=np.bincount(st,minlength=ns)
  order=[0]+sorted(range(1,ns),key=lambda i:-cnt[i])
  inv=np.empty(ns,dtype=np.int64)
  inv[order]=np.arange(ns)
  self.comp={v:V[order]for v,V in comp.items()}
  self.start=[int(inv[i])for i in start]
  back=np.array([0]+[D.index(p[1])for p,_ in self.states[1:]])[st]
  j=np.arange(nr)-np.asarray(first)[st-1]
  perm=np.lexsort((inv[st],j))
  self.nx,self.cl,st,back,j=inv[nx][perm],cl[perm],inv[st][perm],back[perm],j[perm]
  rows=[np.flatnonzero(j==i)for i in range(int(j.max())+1)]
  check(all((st[r]==np.arange(1,len(r)+1)).all()and(np.diff(r)==1).all()for r in rows)and sum(map(len,rows))==nr,"TB: rows")
  used=[[(e,int(self.nx[r,e]),int(self.cl[r,e]))for e in range(4)if self.nx[r,e]and self.cl[r,e]!=8]for r in range(nr)]
  check(max(map(len,used))==3 and all(self.nx[r,e]==0 for r in range(nr)for e in range(4)if self.cl[r,e]==8),"TB: three steps")
  terms=sorted({t for u in used for t in u})
  num={t:i for i,t in enumerate(terms)}
  self.nt=len(terms)  # the last product is 0
  self.part=[slice(sum(t[0]<e for t in terms),sum(t[0]<=e for t in terms))for e in range(4)]
  self.pn,self.pc=([np.array([t[i]for t in terms[p]])for p in self.part]for i in(1,2))
  ids=np.array([([num[t]for t in u]+[self.nt]*3)[:3]for u in used])
  self.rows=[(int(r[0]),len(r),ids[r].T)for r in rows]
  # pairs of a mark at an arrival: with the exit e in the pair (coefficient be) or without it (al)
  kind={frozenset(p):k for k,p in enumerate(((E,W),(N,S),(E,N),(E,S),(W,N),(W,S)))}
  self.pairs=[]
  for e in range(4):
   inn,out=np.zeros((nr,6),dtype=np.int64),np.zeros((nr,6),dtype=np.int64)
   for b in range(4):
    for c in combinations([z for z in range(4)if z!=b],2):
     if b!=e:
      (inn if e in c else out)[back==b,kind[frozenset(c)]]+=1
   self.pairs.append((inn,out))
  self.opts=[[(E,W)],[(N,S),(S,N)],[(N,E),(E,N)],[(E,S),(S,E)],[(N,W)],[(S,W)]]  # per kind: (end v, start u)
  self.memo,self.pw={},[ceil(self.t0**(3-d)*10**12)for d in range(200)]
  # README (2b): al[u][F] for the neighbour u and the face F (order N, S, E, W), unit 10^-6, rounded up; the pairs in the order of the kinds
  tow,away,side=[ceil(x*10**6)for x in dirs]
  self.al,self.duo=[[tow if u==f else away if u==f^1 else side for f in range(4)]for u in range(4)],((2,3),(0,1),(2,0),(2,1),(3,0),(3,1))
  self.off=ceil(10**6/self.t0**2)
  # TB1 (d): |r| <= 9/25 + C^free per kind at every depth
  check(0<=fo<=co and 0<=fp<=cp,"TB1 (d): the free plane sums are the smaller ones")
  self.top=[c for c,f in((co,fo),(cp,fp))],[F(9,25)+f for f in(fo,fp)]
  self.site=[self.site_table(*s)for s in SUMS]
  self.boxes={}
 def bounds(self,ds):
  """README TB1: at a site with the depths ds: pinned weights / 3 per class, mark coefficients al, be, caps of |r| for the six kinds (unit 1/UG)."""
  m,g,cap,eps=min(ds),10**9,[self.top[1][k>1]for k in range(6)],None
  if m>=6:
   # README (2b): the six pairs; diagonal terms T_0^(6 - 2 d), mixed terms T_0^(4 - d - d')
   pw=[self.pw[d]for d in ds]
   X=[sum(x*y for x,y in zip(r,pw))for r in self.al]
   eps=max(F(9*(self.off*X[u]*X[v]+(10**6-self.off)*sum(x*y*z*z for x,y,z in zip(self.al[u],self.al[v],pw))),25*10**42)for u,v in self.duo)
   cap=[min(x,self.top[0][k>1]+F(ceil(eps*g),g))for k,x in enumerate(cap)]
   eps=F(ceil(eps*10**6),10**6)if eps<F(3,10)else None  # rounded up; many sites share a value
  if(eps,m>=7)not in self.memo:
   self.memo[eps,m>=7]=self.weights(eps,m>=7)
  return*self.memo[eps,m>=7],[ceil(x*UG)for x in cap]
 def weights(self,eps,deep):
  """TB1 (a) - (c): the first three results of bounds() at a site whose correlations are >= -eps (None: not used); deep: all depths >= 7."""
  R,a=[F(y,x)for x,y in H1_CLASS],[1-F(3,5)**2/2]*7
  if eps is not None:
   c=-eps
   x=self.t0**2*eps
   if deep and 1+(self.co+2*self.cp+3*x)/3<F(5,3)*(1-eps/5):
    c=max(c,adv_free_pair(self.co+x,self.cp+x,eps))
   w=adv_weights(c,eps)
   R,a=[min(p,q)for p,(q,_)in zip(R,w)],[max(p,q)for p,(_,q)in zip(a,w)]
  check(all(p>=F(3,5)for p in R),"TB: R_k / 3 >= 1/5")
  f=[p for p,_ in self.free]
  return([up(p/3)for p in R]+[up(F(1,5)),0],[up(max(p/3-F(1,5),F(1,30))/(3*q))for p,q in zip(f,a)]+[0,0],[up(p/(9*q))for p,q in zip(f,a)]+[0,0])
 def site_table(self,sa,sb):
  """bounds() for all least depths (a, b), the opposite faces at max(d, s - d)."""
  out=[np.zeros((DM+1,DM+1,9),dtype=np.int64)for _ in range(3)]+[np.full((DM+1,DM+1,6),[ceil(self.top[1][k>1]*UG)for k in range(6)],dtype=np.int64)]
  for a in range(3,DM+1):
   for b in range(3,DM+1):
    for x,y in zip(out,self.bounds((a,max(a,sa-a),b,max(b,sb-b)))):
     x[a,b]=y
  check(all(bool((x[4:,3:]<=x[3:-1,3:]).all()and(x[3:,4:]<=x[3:,3:-1]).all())for x in out),"TB1: monotone in the depths")
  return out
 def step(self,q,p,V,c,s,out,P):
  """One step of the recursion for the cells of parity p from V on the other parity: products, sums of the rows, the largest row of every state."""
  lo,m=q.span[p]
  for e,(dx,dy)in enumerate(D):
   o=lo+(dx*q.ny+dy+2*p-1)//2
   t=P[self.part[e]]
   np.take(V[:,o:o+m],self.pn[e],axis=0,out=t,mode="clip")
   t*=c[e]
  for r0,k,ids in self.rows:
   Y=P.take(ids[0],axis=0)
   Y+=P.take(ids[1],axis=0)
   Y+=P.take(ids[2],axis=0)
   if s is not None:
    Y+=s[r0:r0+k]
   if r0:
    np.maximum(out[:k],Y,out=out[:k])
   else:
    out[:]=Y
  return out
 def solve(self,q,w,src,zero,edge,floor,V,sig):
  """README TB2: integers J (states, box; unit 1/Z_GRID), J >= largest row of (sum_e w_e J(next) + src), 0 at zero, edge on the edge of the box, with floor >= 1 within two steps of the edge."""
  ns,ft=self.ns,np.float32
  def split(X):  # interior positions -> cells of the two parities in the rows 1 .. nx - 2
   out=[]
   for p in(0,1):
    Y=np.zeros((X.shape[0],q.span[p][1]),X.dtype)
    Y[:,q.pos[p]]=X[:,q.src[p]]
    out.append(Y)
   return out
  def fix(X,p,one):
   if floor:
    X[:,q.near[p]]=np.maximum(X[:,q.near[p]],one)
   X[:,q.rim[p]]=edge*one
   for a,b in zero:
    if a==p:
     X[:,b-q.span[p][0]]=0
   return X
  W,S=split(w),[None,None]if src is None else split(src)
  ci=[[x[c]for c in self.pc]for x in W]
  cf=[[(c/Z_GRID).astype(ft)for c in x]for x in ci]
  sf=[None if x is None else(x/float(Z_GRID)**2).astype(ft)for x in S]
  V=np.zeros((ns,q.nx*q.ny),ft)if V is None else V.reshape(ns,-1)
  V=[V[:,p::2].copy()for p in(0,1)]
  def sweep(V,p,c,s,one,add,buf):
   lo,m=q.span[p]
   X=self.step(q,p,V[1-p],c[p],s[p],*buf[p])
   return fix(X+ft(sig)if add else-(-X//Z_GRID),p,one)
  def rim(V,one):
   for p in(0,1):
    lo,m=q.span[p]
    V[p][:,:lo]=V[p][:,lo+m:]=edge*one
    V[p][:,lo+q.rim[p]]=edge*one
    V[p][0]=0
  rim(V,1)
  buf=[(np.empty((ns-1,m),ft),np.zeros((self.nt+1,m),ft))for _,m in q.span]
  cut=[slice(lo,lo+m)for lo,m in q.span]
  last,best,mem=None,math.inf,3
  for _ in range(300):
   X=V[0][1:,cut[0]].ravel()
   V[1][1:,cut[1]]=sweep(V,1,cf,sf,1,True,buf)
   G=sweep(V,0,cf,sf,1,True,buf).ravel()
   R=G-X
   err=float(np.abs(R).max())
   shape=ns-1,q.span[0][1]
   if err<0.4*sig:
    V[0][1:,cut[0]]=G.reshape(shape)
    V[1][1:,cut[1]]=sweep(V,1,cf,sf,1,True,buf)
    break
   if err>4*best:
    last=None
   best=min(best,err)
   if last is None:
    k,dG,dR,gram=0,np.empty((mem,G.size),ft),np.empty((mem,G.size),ft),np.zeros((mem,mem))
   else:
    i=k%mem
    dG[i],dR[i]=G-last[0],R-last[1]
    k+=1
    m=min(k,mem)
    gram[i,:m]=gram[:m,i]=dR[:m]@dR[i]
   last,Y=(G,R),G
   if k:
    c=np.linalg.solve(gram[:m,:m]+np.eye(m)*1e-7*np.trace(gram[:m,:m]),dR[:m]@R)
    Y=np.maximum(G-c.astype(ft)@dG[:m],0)
   V[0][1:,cut[0]]=fix(Y.reshape(shape).copy(),0,1)
  J=[np.ceil(x.astype(np.float64)*Z_GRID).astype(np.int64)+1 for x in V]
  rim(J,Z_GRID)
  for p in(0,1):
   J[p][1:,cut[p]]=fix(J[p][1:,cut[p]].copy(),p,Z_GRID)
  buf=[(np.empty((ns-1,m),np.int64),np.zeros((self.nt+1,m),np.int64))for _,m in q.span]
  for _ in range(60):
   check(all(int(x.min())>=0 and int(x.max())<=32*Z_GRID for x in J),"TB: range")
   Y=[sweep(J,p,ci,S,Z_GRID,False,buf)for p in(0,1)]
   if all(bool((Y[p]<=J[p][1:,cut[p]]).all())for p in(0,1)):
    full=np.zeros((ns,q.nx*q.ny),ft)
    full[:,::2],full[:,1::2]=V
    return J,full.reshape(ns,q.nx,q.ny)
   for p in(0,1):
    J[p][1:,cut[p]]=np.maximum(J[p][1:,cut[p]],Y[p])
  raise RuntimeError("TB: no supersolution")
 def box(self,ex):
  """Box (lx, hx, ly, hy) around the centre: geometry, completions at the successors of every position, free walks to the edge (h2, h4 of README TB2)."""
  if ex not in self.boxes:
   q=SimpleNamespace(ex=ex,nx=ex[1]-ex[0]+1,ny=(ex[3]-ex[2]+1)|1)  # odd row length, if necessary one unused column behind the edge
   x,y=np.meshgrid(np.arange(ex[0]+1,ex[1]),np.arange(ex[2]+1,ex[3]),indexing="ij")
   q.x,q.y=x.ravel(),y.ravel()
   q.n=q.x.size
   near=(q.x<=ex[0]+2)|(q.x>=ex[1]-2)|(q.y<=ex[2]+2)|(q.y>=ex[3]-2)
   flat=(q.x-ex[0])*q.ny+q.y-ex[2]
   # per parity: first cell and number of cells in the rows 1 .. nx - 2; places of the interior positions; the other cells (edge); near the edge
   q.span,q.src=[((q.ny+1-p)//2,((q.nx-1)*q.ny+1-p)//2-(q.ny+1-p)//2)for p in(0,1)],[np.flatnonzero(flat%2==p)for p in(0,1)]
   q.pos=[flat[i]//2-q.span[p][0]for p,i in enumerate(q.src)]
   q.rim=[np.setdiff1d(np.arange(q.span[p][1]),q.pos[p])for p in(0,1)]
   q.near=[q.pos[p][near[q.src[p]]]for p in(0,1)]
   check(min(-ex[0],ex[1],-ex[2],ex[3])>=4 and max(-ex[0],ex[1],-ex[2],ex[3])<=self.br,"TB2: box")
   q.at=lambda x,y:divmod((x-ex[0])*q.ny+y-ex[2],2)[::-1]  # (parity, cell)
   def val(J,e):
    p,i=q.at(*D[e])
    return F(int(J[p][self.start[e],i]),Z_GRID)
   q.val=val
   free=np.repeat(self.w0[:,None],q.n,axis=1)
   four=lambda J:[val(J,e)for e in range(4)]  # only the values at the start states are kept
   q.free=[four(self.solve(q,free,None,[],1,f,None,1e-6)[0])for f in(False,True)]
   # second pinned walk (h4): there may be a defect on an edge line, so the edge lines count as faces: weights by the distances to them
   w=np.array([self.bounds(d)[0]for d in zip(*(z.tolist()for z in(ex[3]-q.y,q.y-ex[2],ex[1]-q.x,q.x-ex[0])))],dtype=np.int64).T
   q.h4=four(self.solve(q,w,None,[],1,True,None,1e-6)[0])
   self.boxes[ex]=q
  return self.boxes[ex]
 def cell(self,a,a1,b,b1,s,T,warm,lat):
  """Bounds (per kind and end) for all centres with least depths in a .. a1 (vertical), b .. b1 (horizontal) in the family with depth sums >= s (README TB3, TB5)."""
  far=lambda d,d1,t:t-d1 if 2*d1<t else max(d,(t+1)//2)  # min of max(t - x, x) over x = d .. d1
  L=HALF[max(k for k in HALF if k<=min(a,b))]
  fa,fb=far(a,a1,s[0]),b if lat else far(b,b1,s[1])
  q=self.box((-min(L,fb-2),min(L,b-2),-min(L,fa-2),min(L,a-2)))
  near=[np.minimum(x,DM)for x in(a-q.y,b-q.x)]
  opp=[np.minimum(x,DM)for x in(fa+q.y,fb+q.x)]
  # the opposite face can be the nearer one for some centre of the step
  flip=[z<0 if 2*d1>=t else 2*(d1-z)>t for z,d1,t in((q.y,a1,s[0]),(q.x,b1,s[1]))]
  ya,xb=np.minimum(near[0],opp[0]),np.minimum(near[1],opp[1])
  check(int(ya.min())>=3 and int(xb.min())>=3,"TB2: all sites of the box have depths >= 3")
  w,al,be=[x[ya,xb].T for x in self.site[SUMS.index(s)][:3]]
  if warm and warm[0]!=q.ex:  # proposals of another box, cut or continued
   ix,iy=[np.clip(np.arange(q.ex[i],q.ex[i]+k),warm[0][i]+1,warm[0][i+1]-1)-warm[0][i]for i,k in((0,q.nx),(2,q.ny))]
   warm=q.ex,{k:v[:,ix][:,:,iy]for k,v in warm[1].items()}
  check(not lat or q.ex[0]==-q.ex[1],"TB5: symmetric box")
  warm,new,out=warm[1]if warm else{},{},[]
  h,new[0]=self.solve(q,w,None,[],1,False,warm.get(0),1e-6)
  b0=self.br
  go={v:[self.comp[v][:,q.x+dx+b0,q.y+dy+b0][self.nx[:,e]]for e,(dx,dy)in enumerate(D)]for v in self.ends}
  for i,U in enumerate(T):
   if lat:  # A(a'), B(a') QB^x (east face), B(a') of the mirror kind QB^-x (west face)
    G=np.stack([np.maximum(U[k,near[0]],np.where(flip[0],U[MIR_N[k],opp[0]],0))for k in range(6)])
    if i:
     g=10**9
     p={x:ceil(QB**(x if i==1 else-x)*g)for x in range(q.ex[0],q.ex[1]+1)}
     G=np.array(-(-G.astype(object)*np.array([p[int(x)]for x in q.x],dtype=object)//g),dtype=np.int64)
   else:
    G=np.stack([np.maximum.reduce([U[k,near[0],near[1]],np.where(flip[0],U[MIR_N[k],opp[0],near[1]],0),np.where(flip[1],U[MIR_E[k],near[0],opp[1]],0),np.where(flip[0]&flip[1],U[MIR_E[MIR_N[k]],opp[0],opp[1]],0)])for k in range(6)])
   sig=max(1e-8,min(1e-6,4e-4*float((U[:,a]if lat else U[:,a,b]).min())/UG))
   mark=[-(-(be[self.cl[:,e]]*(inn@G)+al[self.cl[:,e]]*(oth@G))//UG)for e,(inn,oth)in enumerate(self.pairs)]
   X=X if i==2 else{}
   for v in self.ends:
    if i==2 and v>1:
     continue  # v = N, S: the west term from u is the east term from the mirror image of u (box and weights are symmetric)
    src=sum(m*g for m,g in zip(mark,go[v]))
    X[v],new[i,v]=self.solve(q,w,src,[q.at(0,0),q.at(*D[v])],0,False,warm.get((i,v),new.get((1,v))),sig)
   beta=lambda u,v:0 if i else F(9,25)*(q.val(h,u)*q.h4[v]+q.free[0][u]*q.free[1][v])
   out.append([[beta(u,v)+q.val(X[v],u^1 if i==2 and u<2<=v else u)for v,u in o]for o in self.opts])  # per kind: one value for every end u
  return out,(q.ex,new)
 def expand(self,C):
  """The bounds used at the marks: T0, T1, T2 (6, DM+1, DM+1) and A, B (6, DM+1) from the values C of the cells; nonincreasing in the depths (raised if necessary)."""
  fall=lambda X,ax:np.flip(np.maximum.accumulate(np.flip(X,ax),axis=ax),ax)
  X,T=np.full((6,DM+1,DM+1),ceil(F(18,25)*UG),dtype=np.int64),[]
  for t in range(3):  # T1 may use T0, T2 may use T0 and T1; T0 and T2 also hold with the axes exchanged
   X=np.minimum(X,self.site[t][3].transpose(2,0,1))
   if t==2:
    X=np.minimum(X,X.transpose(0,2,1)[SW])
   for(u,a,a1,b,b1),v in C.items():
    if u==t:
     p,r=slice(a,min(a1,DM)+1),slice(b,min(b1,DM)+1)
     X[:,p,r]=np.minimum(X[:,p,r],v[:,None,None])
     if t!=1:
      X[:,r,p]=np.minimum(X[:,r,p],v[SW][:,None,None])
   T.append(fall(fall(X,1),2))
  A=T[2][:,:,B0].copy()
  B=np.zeros_like(A)
  for(u,a,a1,_,_),v in C.items():
   if u>2:
    (A if u==3 else B)[:,a:min(a1,DM)+1]=v[:,None]
  A=fall(np.maximum(A,A[MIR_E]),1)  # valid for either horizontal face as the nearer one
  g=10**9
  for b in range(3,B0):  # T2(a, b) <= A(a) + B(a) QB^(B0 - b)
   B=np.maximum(B,-(-np.maximum(T[2][:,:,b]-A,0)*ceil(QB**(b-B0)*g)//g))
  B[:,:3]=B[:,3:4]
  return*T,A,fall(B,1)
 def certify(self):
  """README TB3 - TB5. Returns T1, T2 (6, DM+1, DM+1) and A, B (6, DM+1)."""
  rows=[[int(x)for x in r.split()]for r in TABLE.split("\n")if r]
  check(len(rows)==len(CELLS)==len(set(CELLS))and all(len(r)==7 and min(r)>=0 for r in rows),"TB: data")
  C={c:np.array([x<<r[0]for x in r[1:]],dtype=np.int64)for c,r in zip(CELLS,rows)}
  *T,A,B=self.expand(C)
  warm,worst=None,F(0)
  for c in sorted((c for c in CELLS if c[0]<4),key=lambda c:(c[0],c[1],-c[3])):
   t,a,_,b,_=c
   if t<3 and bool((C[c]>=self.site[t][3][a,b]).all()):
    continue  # TB1 (d) is enough for all kinds
   val,warm=self.cell(*c[1:],SUMS[min(t,2)],[A,B,B[MIR_E]]if t==3 else[T[t]],warm,t==3)
   last=min(c[2],DM)  # A and B are nonincreasing: the last depth of the step has the least values
   goal=[C[c]]if t<3 else[A[:,last],B[:,last],B[MIR_E,last]]
   for k in range(6):
    if t==3 or int(goal[0][k])<int(self.site[t][3][a,b,k]):  # else TB1 (d) is enough
     # README TB5: one end u must satisfy all the inequalities (A, the east and the west term of B)
     ratio=min(max(v[k][j]*UG/int(z[k])for v,z in zip(val,goal))for j in range(len(self.opts[k])))
     worst=max(worst,ratio)
     check(ratio<1,f"TB: cell {c}, kind {k}")
  print(f"depth tables: {len(CELLS)} cells, largest ratio {float(worst):.5f}",flush=True)
  return T[1],T[2],A,B
def certify_lower_bound():
 # Step 1: 3-tier terminal barriers
 T0=F(1275,1000)
 T_INT,T_C=F(1465,1000),F(143,100)
 Q=F(145,100)  # NEW (#329941: 33/25): decay rate of the response profile
 H_PERP=F(7,5)
 K_UP=3  # sweeps from the middle: rows ym, ym + 1 .. ym + K_UP, then ym - 1 .. 4, then the rest
 RHO_H1=[(F(b,a),F(1))for a,b in H1_CLASS]  # README DW8 (only the first entries are used)
 check(all(x>=F(3,5)for x,_ in RHO_H1),"DW4: R_k / 3 >= 1/5")
 D0,D_START=adv_terminal(10,T0,RHO_H1,"H1",parts=True)
 histories.cache_clear()
 gc.collect()
 c_h1_o,c_h1_p,_=adv_plane(RHO_H1,0,"H1",m=6)
 EPS=F(175,10000)
 # README DW1, DW2: where every correlation is >= -eps, the pair (f, o) with a fresh corner has correlation >= w^2 - eps
 RHO_INT=adv_weights(adv_free_pair(c_h1_o+T0**4*EPS,c_h1_p+T0**4*EPS,EPS),EPS)
 check(all(x>=F(3,5)for x,_ in RHO_INT),"DW4: R_k / 3 >= 1/5")
 D_INT=adv_terminal(10,T_INT,RHO_INT,f"int(eps={float(EPS)})")
 D_C=adv_terminal(10,T_C,RHO_INT,"corner (all end states)",any_end=True)
 # free law: no pins, all correlations >= 0, upper bounds with the weights 1/3, 1/5
 c_fr_o,c_fr_p,_=ray_upper(F(1,3),F(1,3),0,m=8,r_box=10,label="free-plane")
 RHO_FREE=adv_weights(adv_free_pair(c_fr_o,c_fr_p,F(0)),F(0))
 check(all(x>=F(3,5)for x,_ in RHO_FREE),"DW4: R_k / 3 >= 1/5")
 check(all(x<=y for(x,_),(y,_)in zip(RHO_FREE,RHO_INT)),"RP1: the weights of tier int are valid for the free law")
 for name,w in(("int",RHO_INT),("free",RHO_FREE)):
  print(f"departure ratios {name} (straight with 0, 1, 2 free pairs; turn with 0, 1 (other), 1 (own), 2): {[round(float(x), 5) for x, _ in w]}",flush=True)
 adv_states.cache_clear()
 gc.collect()
 # Verify E_UP > e via Taylor series through degree 12 + geometric tail:
 check(series_lo(1,12)+F(14,13*factorial(13))<E_UP,"E_UP")
 check(E_UP<3,"E_UP < 3")
 # Response bound (README RP5), rectangles with sides >= SIDE: a departure site has all depths >= BETA + 1 and at most one of them <= BETA_C, so C^tau >= -EPS there.
 BETA,BETA_C,SIDE=11,18,40
 check(all(F(9,25)*D0**2*(T0**(3-d)+T0**(3-max(SIDE+1-d,BETA_C+1))+2*T0**(2-BETA_C))**2<=EPS for d in range(BETA+1,BETA_C+2)),"beta, beta', eps")
 check(7<=BETA<BETA_C and SIDE>=2*BETA_C,"RP5: beta, beta', sides")
 R2_MIN=30  # least half-width of the bridges of pass 2 (README TB)
 R_MIN=44  # every bridge that uses W0 has half-width >= R_MIN (checked for r2, in tile() and for the large rectangles below)
 check(2*R_MIN+1>=SIDE,"RP5: sides of the rectangles")
 # Step 2: NEW RESPONSE PROFILE (README section RP): |C^tau - C^0| <= h * sum_F f(d_F - BETA).
 R_BOX,M_BOX=8,6
 kernels=adv_kernels(R_BOX,M_BOX,Q,RHO_INT,RHO_FREE,H_PERP,[(-R_BOX,-2),(-1,-1),(0,0),(1,1),(2,2),(3,3),(4,5),(6,R_BOX)])
 outs=[(F(0),F(0))]*4  # the bins contain all marks, also outside the box
 c25=F(9,25)
 Q_C=F(142,100)  # tail ratio of the corner profile g
 plane=[(c25*D0*D_INT*(T0**2+3*T0**(2-BETA)),T_INT*T0),(c25*D_INT**2*(T_INT**2+3*T_INT**(2-BETA)),T_INT**2)]
 f_resp,X0_F=response_profile(kernels,outs,R_BOX,Q,Q,lambda x0:plane,"f (faces)",50,F(9,25)+EPS)
 corner_terms=[(c25*D_C*D0*T0**2,T_C*T0),(c25*D_C*D_INT*T_INT**2,T_C*T_INT),(3*c25*D_C*(D0*T0**(2-BETA-X0_F)+D_INT*T_INT**(2-BETA-X0_F)),T_C)]
 g_resp,_=response_profile(kernels,outs,R_BOX,Q,Q_C,lambda x0:corner_terms,"g (corners)",40,F(9,25)+EPS)
 X1_RESP=60  # f is geometric with ratio Q from here on
 histories.cache_clear()
 boxes.cache_clear()
 gc.collect()
 # Step 3: Local patches (spin patches; 8-site Row 3 and 5-site Row 2 for H < H_NEW; 8-site 4-nbr ring at the seam) NEW PATCH:
 p=F(3,5)
 check(mean_bound(1,p,0)==F(4,9),"s=4/9")
 check(mean_bound(p,F(1,2),0)==F(1,3)and mean_bound(1,F(1,3),0)==F(2,5),"s=2/5")
 check(mean_bound(1,p,F(2,5))==F(134,265),"row1 mean bound")
 # NEW SPIN PATCHES (README section Q): columns -2..2, rows -1..2 around the deleted site (rows -2..1 for row 2), tested per total spin J.
 one=F(1)
 unit4=(one,)*4
 S_LOW=mean_bound(1,mean_bound(p,F(1,2),0),0)  # (+-1, lo - 1): four deleted rows behind
 check(S_LOW==F(2,5),"s = 2/5")
 lo_p7,hi_p7,osc_p7=certify_spin_patch("width 5, long",-1,3,S_LOW,(one,p,one),(one,)*5,F(10467,10000),F(11632,10000))
 # README Q2, Q3: wide bridges only (r >= 3): (+-3, 0) averaged, and for the long patch also (+-3, 2)
 check(R_MIN>=3,"wide patches")
 lo_w7,hi_w7,osc_w7=certify_spin_patch("wide, long",-1,3,S_LOW,(one,p,one),(one,p,one,p,one),F(10539,10000),F(11545,10000))
 lo_s7,hi_s7,osc_s7=certify_spin_patch("wide, start",-1,2,p,(one,p,one),(one,p,one,one),F(10385,10000),F(11706,10000))
 lo_n5,hi_n5,osc_n5=certify_spin_patch("start",-1,2,p,(one,p,one),unit4,F(10320,10000),F(11779,10000))
 # README Q: the hypothesis of the two start patches (at least one deleted row behind) also covers the rows further on
 (lo_pw,hi_pw,osc_pw),(lo_p5,hi_p5,osc_p5)=(lo_s7,hi_s7,osc_s7),(lo_n5,hi_n5,osc_n5)
 lo_n3,hi_n3,osc_n3=certify_spin_patch("row 3",-1,2,S_LOW,(one,one,one),unit4,F(10328,10000),F(11760,10000))
 lo_n2,hi_n2,osc_n2=certify_spin_patch("row 2",-2,1,S_LOW,(one,one,one),unit4,F(9823,10000),F(12036,10000))
 lo_r3,hi_r3,osc_r3=certify_8site("Row3",F(2,5),F(1),F(1),F(161,162),F(239,197))
 lo_r2,hi_r2,osc_r2=certify_5site_row2(F(44,47),F(113,91))
 lo_4n,hi_4n,osc_4n=certify_4nbr_ring(F(196,205),F(402,271))
 site_tensor_ud.cache_clear()
 block_indices.cache_clear()
 gc.collect()
 # Row 1 / Row H analytic bound (p' = 134/265), used for H < H_NEW only:
 p1=F(134,265)
 osc_r1=certify_log_ratio(1+(2*p1+p1*p1)/3,1-(1+2*p1*p1)/6,10**6)
 H_NEW=12  # from this height on the end rows use the new patches (at least four deleted rows behind rows 3 and H-2)
 lcr_open=last_row_cross_ratio(p1,F(1192,1000))  # each of the rows 1 and H; enters W as lcr_open / 2
 # periodic transverse direction: rows 3, 2, H-2, H-1, then H (patch "row 2", its upper neighbour has no further leg), then row 1 without a pin
 mu0=mean_bound(1,S_LOW,S_LOW)
 lcr_free=2*certify_log_ratio(1+mu0*mu0/3,1-mu0*mu0/3,10**6)
 lcr_last=max(lcr_open,osc_n2+lcr_free/2)
 # 4-point oscillation at deep y0 using lo_4n:
 osc_4pt=certify_log_ratio(lo_4n+2*(p**4/5),lo_4n,10**6)
 # Uniform short-height bounds (H <= 6) and Pass 3 / short-row fallbacks:
 check(E_UP**4<5*series_lo(F(24,10)),"4-unit-nbr 2.4")
 check((1+(p*p+2*p)/3)/(1-(1+2*p*p)/6)<series_lo(F(8,10)),"pin-3nbr 0.8")
 check((1+p*p)/(1-p*p/2)<series_lo(F(51,100)),"int-3nbr 0.51")
 # Response prefactors B (3-nbr) and B4 (4-nbr at y0):
 A_min=min(lo_pw,lo_w7,lo_s7,lo_p5,lo_n5,lo_n3)  # the rows of the sweeps between the seams (row costs below)
 check(A_min>=F(988,1000),"A_min")
 # NEW (README RP4): one face at depth d costs face(d) for a row with three neighbours, face4(d) for the row with four.
 C_FACE=F(2,3)*(1+2*H_PERP)/A_min
 C_FACE4=F(2,3)*(2+4*H_PERP)/lo_4n
 GR=10**24
 @lru_cache(None)
 def face(d):
  return F(ceil(C_FACE*f_resp(d-BETA)*GR),GR)
 @lru_cache(None)
 def face4(d):
  return F(ceil(C_FACE4*f_resp(d-BETA)*GR),GR)
 def face_tail(d):
  """Upper bound for the sum of face(d') over d' >= d (f is geometric beyond X1_RESP)."""
  top=max(d,BETA+X1_RESP)
  return sum(face(x)for x in range(d,top))+C_FACE*f_resp(top-BETA)/(1-1/Q)
 @lru_cache(None)
 def corner(r):
  """README RP6: corner part of all rows of a bridge of half-width r (any height)."""
  lo_m=max(r+2,BETA_C+X1_RESP)
  tail=sum(g_resp(m-BETA_C)for m in range(r+2,lo_m))+g_resp(lo_m-BETA_C)/(1-1/Q_C)
  return F(ceil(4*C_FACE*((r+4)*g_resp(r+1-BETA_C)+tail)*GR),GR)
 # f(x) Q^x is nondecreasing and constant from X1_RESP on, so face(d) <= B Q^(2 - d) for every d (lateral budgets below)
 B=ceil(C_FACE*f_resp(X1_RESP)*Q**(X1_RESP+BETA-2))
 B4=ceil(C_FACE4*f_resp(X1_RESP)*Q**(X1_RESP+BETA-2))
 check(B4<=3*B,"B4 <= 3B so longitudinal budget <= 2*B*H*q^(1-r)")
 print(f"corner(60, 70, 80, 100) = {[float('%.3g' % corner(r)) for r in (60, 70, 80, 100)]}",flush=True)
 H_TAB,H_T2=SUMS[1][0],SUMS[2][0]  # README TB: T1 holds for depth sums >= H_TAB and widths >= 61, T2 for depth sums >= H_T2
 print(f"B = {B}, B4 = {B4} (osc_r1={osc_r1}, osc_4pt={osc_4pt})",flush=True)
 # Step 4: costs of the rows
 def base_cost(j,room):
  """Patch cost of a row with j >= 1 deleted rows directly behind it, wide bridges (README section Q). room: the long patch fits, i.e."""
  return osc_s7 if j<4 else(min(osc_pw,osc_w7)if room else osc_pw)
 # Step 5: Compute uniform W0 across ALL heights H >= 1 for wide bridges (r >= R_MIN)!
 ends6=2*(osc_r3+osc_r2+osc_r1)  # H < H_NEW
 endsn=2*(osc_n3+osc_n2)+lcr_last  # H >= H_NEW (README section E2): rows 3, 2, H-2, H-1 and the direct cross ratio of rows 1, H
 # README TB: cost of a row from the six kinds of the depth tables, three neighbours (cost3) and four (cost4)
 T1,T2,TA,TB_=DepthTables(T0,D0,c_h1_o,c_h1_p,RHO_FREE,c_fr_o,c_fr_p,D_START).certify()
 gc.collect()
 cost3=lambda u:F(ceil(F(2,3)*F(int(u[0]+max(u[2]+u[4],u[3]+u[5])),UG)/A_min*GR),GR)
 cost4=lambda u:F(ceil(F(2,3)*F(int(sum(u)),UG)/lo_4n*GR),GR)
 rot=lambda u:[u[k]for k in SW]
 Q7=F(ceil(QB**(B0-R_MIN-1)*GR),GR)
 @lru_cache(None)
 def depth_cost(d,far,H,lat,four):
  """Response cost of a row with transverse depths d <= far, H >= H_TAB. lat = 1: pass 2, the rows with d >= B0 are counted in lateral() below; lat = 0: half-width >= R_MIN."""
  c=cost4 if four else cost3
  if H<H_T2:
   return c(T1[:,d,30])
  if d<=20 or lat:
   return c(T2[:,d,30])if d<B0 else F(0)
  if d<=33:
   return c(TA[:,d])+2*Q7*c(TB_[:,d])
  return face4(d)+face4(far)if four else face(d)+face(far)
 def w_rows(H,ym,low_only=False,lat=0):
  """Rows 4 .. H-3 in the order ym, ym + 1 .. ym + up, ym - 1 .. 4, ym + up + 1 .. H - 3 (transverse part of the response bound; the lateral part is the budget J). low_only: only the rows ym .. 4 and ym + 1 .."""
  up=min(K_UP,H-3-ym)
  check(ym>=4 and up>=0,"sweep order")
  resp=H>=H_TAB  # otherwise the response bound is not used
  def cost(c,y):
   return min(c,depth_cost(min(y-1,H+1-y),max(y-1,H+1-y),H,lat,0))if resp else c
  w=min(osc_4n,osc_4pt+depth_cost(min(ym-1,H+1-ym),max(ym-1,H+1-ym),H,lat,1))if resp else osc_4n
  for y in range(ym+1,ym+up+1):
   w+=cost(base_cost(y-ym,y<=H-4),y)
  for y in range(4,ym):  # behind: rows y + 1 .. ym + up
   c=osc_n3 if y==4 and H>=H_NEW else base_cost(ym+up-y,y>=6)
   w+=cost(c,y)
  if not low_only:
   for y in range(ym+up+1,H-2):
    w+=cost(base_cost(y-ym,y<=H-4),y)
  return w
 H_CUT=140
 Y0=H_CUT//2
 # H >= H_CUT: start at y0 = Y0. Rows <= Y0 + K_UP: every bound decreases when H grows, so H = H_CUT is the worst case. Rows y > Y0 + K_UP, indexed by k = H - 2 - y >= 1 (upper depth k + 3, lower depth >= Y0 + K_UP):
 K_TAIL=60
 def w_large(lat):
  s=sum(min(base_cost(K_UP+1,k>=2),depth_cost(k+3,Y0+K_UP,H_CUT,lat,0))for k in range(1,K_TAIL))
  return endsn+w_rows(H_CUT,Y0,True,lat)+s+(0 if lat else face_tail(K_TAIL+3)+face_tail(Y0+K_UP))
 W_large=w_large(0)
 def c5_of(H):
  """README U5: half of the log cross ratio of a bridge of width 5 and height H (the sweeps of pass 3)."""
  if H<7:
   return W_short
  if H<9:
   return osc_4n+4*F(51,100)+2*osc_r1+osc_n5
  return ends6+osc_4n+osc_n5*(H-7)if H<H_NEW else endsn+osc_4n+3*osc_n5+osc_p5+osc_p7*max(0,H-11)
 def chain(H,m=10):
  """README U5: m bridges of width 5 in a row (width 6 m - 1, or >= 6 m + 1): half of C tanh(C/4)^(m-1), C = 2 c5; tanh(C/4) = 1 - 2/(e^(C/2) + 1)."""
  c=c5_of(H)
  n=floor(c)
  t=1-2/(E_UP**n*series_hi(c-n,20)+1)
  return c*F(ceil(t*10**9),10**9)**(m-1)
 check(2*R2_MIN+1>=6*10+1,"U5: width")
 # Check EVERY integer H in 1..H_CUT-1! README DW6: H <= 4: sweep from row 1, first row 2.4, the last row (a pin ahead) 0.8, the rows between 0.51 each. H = 5, 6: first row 3 (four neighbours;
 W_short=max([F(24,10)]+[F(24,10)+F(8,10)+F(51,100)*(h-2)for h in(2,3,4)]+[osc_4n+F(51,100)*(h-3)+2*F(8,10)for h in(5,6)])
 W_max_med=W2_short=max(min(W_short,chain(h))for h in range(1,7))
 H_worst=6
 W2={}  # pass 2, without the rows with both transverse depths >= B0
 for H in range(7,H_CUT):
  if H<=8:
   wh=osc_4n+4*F(51,100)+2*osc_r1+(osc_n5 if H==8 else F(0))
  else:
   ends=ends6 if H<H_NEW else endsn
   starts={4}if H<H_TAB else({4}|set(range(14,H//2+1,2))if H<80 else{H//2-3,H//2})
   wh=min(ends+w_rows(H,ym)for ym in starts)
   if H>=H_T2:
    W2[H]=min(ends+w_rows(H,ym,False,1)for ym in starts)
  if H<H_T2:
   wh=min(wh,chain(H))
   W2[H]=wh
  if wh>W_max_med:
   W_max_med,H_worst=wh,H
 W0=F(ceil(max(W_large,W_max_med)*10**9),10**9)
 W2_low=max(W2_short,*(W2[H]for H in range(7,2*B0)))
 W2_high=max(w_large(1),*(W2[H]for H in range(2*B0,H_CUT)))
 def lateral(r,side):
  """README TB: the rows with both transverse depths >= B0 (tables with the axes exchanged) and the lateral part of the first row."""
  a,b=rot(TA[:,r+1]),rot(TB_[:,r+1])
  return side*cost3(a)+2*cost3(b)/(1-1/QB)+cost4(a)+2*cost4(b)
 def w_pass2(r,side):
  return F(ceil(max(W2_low,W2_high+lateral(r,side))*10**6),10**6)
 print(f"pass 2: W2_low={float(W2_low):.4f}, W2_high={float(W2_high):.4f}",flush=True)
 print(f"W_large={float(W_large):.4f}, W_max_med={float(W_max_med):.4f} (H = {H_worst}) => uniform W0={float(W0):.4f}",flush=True)
 # NEW J (README section J): the longitudinal budgets of #300677 section 4 (there J1 = 1/2, J2 = 2) are free parameters: bridges of half-width r and height <= H with 2 B H q^(1-r) <= J have log cross ratio <= 2 (W0 + J).
 J1=F(7,200)  # free budget of the large rectangles and the torus; the budget J2 of pass 2 is chosen below
 R_LARGE=100  # least half-width of the bridges for the large rectangles and the torus (checked below)
 C1=F(ceil(2*(W0+J1+corner(R_LARGE))*10**4),10**4)  # large rectangles and torus only; it no longer enters the power
 check(2*(W0+J1+corner(R_LARGE))<=C1,"C1 bound")
 N_EXP=34  # cutoff of the large rectangles only (was 20): the sides below it are cut by NEW TILING, so N enters only through bridge widths ~ log N
 logq_lo=F(floor(1000*math.log(Q)),1000)  # float proposal
 check(E_UP**int(1000*logq_lo)<Q**1000,"log Q > logq_lo")
 # large rectangles (longest side l >= N): r = 1 + ceil(log(2 B l / J1) / log q), so 2 B l q^(1-r) <= J1 (#300677: log(4Bl), J1 = 1/2) L4B:
 L4B=F(ceil(100*math.log(2*float(B)/float(J1))),100)
 while not 2*B/J1<series_lo(L4B,48):
  L4B+=F(1,100)
 check(2*B/J1<series_lo(L4B,48),"log(2B/J1) < L4B")
 ALPHA_B=F(ceil((6+(2*L4B+2*N_EXP)/logq_lo)/N_EXP*100),100)
 check(6+(2*L4B+2*N_EXP)/logq_lo<=ALPHA_B*N_EXP,"b+1 <= ALPHA_B * log l")
 # NEW LARGE (README section LG): Lemma Z repeated from the longest side M down to N_BIG, M -> max(N_BIG, ceil(sqrt M)), both directions per step, with eps <= 1/M and t <= TAU(log M) gap lines.
 c1_int=floor(C1/2)
 E_C1_HALF=E_UP**c1_int*series_hi(C1/2-c1_int,20)  # > e^(C1/2)
 N_BIG=ceil(E_UP**N_EXP)  # both sides are <= N_BIG after the large rectangles
 U_LG=2*N_EXP+1
 check(N_BIG**2<=series_lo(U_LG,200),"LG: 2 log N_BIG <= 2 N_EXP + 1")
 TAU_LG=(F(U_LG,2)+1)*E_C1_HALF*ALPHA_B*U_LG
 EXP_N_LO=series_lo(N_EXP,120)  # <= e^N_EXP
 check(4*TAU_LG<=EXP_N_LO and N_EXP>=8,"LG: gaps are short")
 rec_loss=18*TAU_LG/EXP_N_LO
 R_LOSS=F(ceil(rec_loss*10**6),10**6)
 check(rec_loss<=R_LOSS,"rec_loss bound")
 # NEW TORUS (README section TO): in each periodic direction two gaps of K_TOR bridges between two arcs, L >= e^L0_EXP.
 L0_EXP=46
 A_TOR=16
 K_TOR=ceil(F(A_TOR,2)*E_C1_HALF)  # theta^K_TOR <= e^-A_TOR
 EPS_T=1/series_lo(A_TOR,60)  # >= e^-A_TOR
 F_T=2*K_TOR*ALPHA_B*L0_EXP/series_lo(L0_EXP,150)  # >= 2 t / L
 check(L0_EXP>N_EXP and F_T<F(1,2)and EPS_T<F(1,4),"torus: gaps are short, eps")
 TORUS=((1+F_T)/(1-2*EPS_T))**2
 # ---- NEW TILING (README section Z). Lemma Z:
 J_T=F(4,100)
 C_T=F(ceil(2*(W0+J_T)*10**4),10**4)
 check(2*(W0+J_T)<=C_T,"C_T bound")
 @lru_cache(None)
 def ect_half(jt):
  ct=F(ceil(2*(W0+jt)*10**4),10**4)
  check(2*(W0+jt)<=ct,"C_T bound")
  ci=floor(ct/2)
  return E_UP**ci*series_hi(ct/2-ci,20)
 def tile(H,c,size=None,jt=J_T):
  """Returns (N, factor, r, k, t): every rectangle l x H' with H' <= H costs at most factor to be cut to N x H'. c, size, jt: free parameters."""
  c=F(c)
  rr=R_MIN
  while not 2*B*H*Q**(1-rr)+corner(rr)<=jt:
   rr+=1
  k=ceil(c/2*ect_half(jt))
  t=k*(2*rr+2)-1
  N=2*t+1 if size is None else size*t
  s=N-2*t
  eps=1/series_lo(c,48)  # >= e^-c >= theta^k
  check(s>=1 and 0<eps<F(1,2)and k>=1,"tile: block length, eps")
  return N,(1+F(t,s+t))/(1-2*eps),rr,k,t
 X1,FZ1,*_z1=tile(N_BIG,14,10**4)  # horizontal, height <= N_BIG
 Y1,FZ2,*_z2=tile(X1,5,20)  # vertical, transverse size <= X1
 prop=None
 for jt3 in(F(4,100),F(6,100),F(8,100)):
  for c3 in range(18,41):
   x2,fz3,*_=tile(Y1,F(c3,20),None,jt3)
   for jt4 in(F(4,100),F(6,100)):
    for c4 in range(18,41):
     y2,fz4,*_=tile(x2,F(c4,20),None,jt4)
     for r in range(R2_MIN,R_MIN-3):
      j2=float(w_pass2(r,x2))
      if y2<=2*r+1 or x2>X1 or y2>Y1:
       continue
      for h in range(4,14):
       b=2*r+1
       est=(math.log(fz3*fz4*ceil(F(y2-b,h))*ceil(F(b+h,h))*(x2-5)*(b+h-1))+2*j2+2*float(osc_p7)*(b+h))
       if prop is None or est<prop[0]:
        prop=(est,jt3,c3,jt4,c4,r,h)
 _,jt3,c3,jt4,c4,r2,h2=prop
 X2,FZ3,*_z3=tile(Y1,F(c3,20),None,jt3)  # horizontal, height <= Y1
 check(X2<=X1<=N_BIG and Y1<=N_BIG,"tile: sizes decrease")
 P_SIDE=X2  # no pass 1; the horizontal side stays X2 until pass 3
 Y2,FZ4,*_z4=tile(P_SIDE,F(c4,20),None,jt4)  # vertical, transverse size <= P_SIDE
 check(Y2<=Y1,"tile: sizes decrease")
 TILE=FZ1*FZ2*FZ3*FZ4
 J2=F(ceil(lateral(r2,P_SIDE)*10**6),10**6)
 C2=F(ceil(2*w_pass2(r2,P_SIDE)*10**6),10**6)
 check(2*max(W2_low,W2_high+lateral(r2,P_SIDE))<=C2,"C2 bound")
 b2=2*r2+1
 check(1<=h2<=b2,"stride 2")
 Q_SIDE=b2+h2
 print(f"free integers: jt3={jt3}, c3={c3}/20, jt4={jt4}, c4={c4}/20, r2={r2}, h2={h2}, J2={float(J2):.4f}",flush=True)
 check(r2>=R2_MIN,"r2 >= R2_MIN")
 # NEW R_MIN: a large-rectangle bridge (longest side l >= N) has r = 1 + ceil(log(2 B l / J1)/log q), so q^(r-1) >= 2 B l / J1 >= 2 B N / J1 >= q^(R_MIN-1) by the check below, i.e. r >= R_MIN;
 check(2*B*EXP_N_LO>=J1*Q**(R_LARGE-1)and R_LARGE>=R_MIN,"large-rectangle widths >= R_LARGE")
 W_p3_max=max(W_short,osc_4n+4*F(51,100)+2*osc_r1+osc_n5,ends6+osc_4n+osc_n5*(H_NEW-1-7),endsn+osc_4n+3*osc_n5+osc_p5+osc_p7*max(0,Q_SIDE-11))  # rows 4; 5, 6, 7; H-3; 8 .. H-4
 C3=F(ceil(2*W_p3_max*10**6),10**6)
 check(2*W_p3_max<=C3,"C3 bound")
 # NEW GRAM (README section G): S = sup K(a,a) K(c,c)/K(a,c)^2 bounds every cross ratio of a width-1 bridge.
 Q_END,SIG1=F(6556,1000),F(6003,2500)
 n_end=gram_end(Q_END)  # H = 2: S <= Q_END^2 (both sites pinned; without a pin the site factor is 5)
 n_one=gram_single_sharp(SIG1)  # H = 1: S <= SIG1^2 (at least one pin; without pins S = 4)
 check(Q_END>=5 and SIG1>=2,"gram: omitted pins")
 C5=F(ceil(2*max(certify_log_ratio(Q_END,1),certify_log_ratio(SIG1,1))*10**4),10**4)
 # NEW DENSITY (README section D): pass 4, a row of H <= 6 = B3 + H3 sites. D_H <= SIG1^2 (H = 1), D_H <= (Q_D^2/M2) QMID^(H-2) (2 <= H <= 6).
 RAD=mean_bound(1,1,1)
 check(RAD==F(3,5),"mean of a spin with three factors")
 Q_D,M2,KAPPA=F(41133,10000),F(1833,5000),F(6117,10000)
 n_dens=dens_end(Q_D,RAD)
 n_lor=lorentz_end(M2,RAD)
 check(lorentz_mid(KAPPA,RAD),"lorentz_mid")
 def lam_up(rad):  # largest eigenvalue of [[1 + r/3, (1 + r)/3], [(1 + r)/3, 1/3 + r/5]], rounded up
  tr,dt=F(4,3)+rad/3+rad/5,(1+rad/3)*(F(1,3)+rad/5)-((1+rad)/3)**2
  s=F(isqrt(floor((tr*tr-4*dt)*10**24))+1,10**12)
  check(s*s>=tr*tr-4*dt>=0,"lam_up")
  return(tr+s)/2
 LAM1,LAM35=lam_up(F(1)),lam_up(RAD)
 KSQ=F(isqrt(floor(KAPPA*10**24)),10**12)
 check(KSQ*KSQ<=KAPPA,"sqrt kappa")
 QMID=LAM1*LAM35/(F(2,3)*KSQ)
 check(QMID>=1,"QMID >= 1: H = 6 is the worst height")
 # omitted pins at an end site: numerators |Phi|^2 = (1 + r/3)^2 + ((1 + r)/3)^2, denominators 4/9 and (1 - r/3)^2 - (1 - r)^2/9
 check(((1+RAD/3)**2+((1+RAD)/3)**2)*F(20,9)/F(4,9)<=Q_D**2 and(1-RAD/3)**2-(1-RAD)**2/9>=M2,"density: omitted pins")
 D_MAX=Q_D**2/M2*QMID**4
 C4=certify_log_ratio(D_MAX,1,10**6)
 check(SIG1**2<=D_MAX,"C4 covers H = 1")
 print(f"NEW GRAM / DENSITY: boxes end={n_end}, single={n_one}, dens={n_dens}, lorentz={n_lor}; C5 = {C5}, QMID = {float(QMID):.6f}, C4 = {C4}",flush=True)
 # NEW BASE (README section B'). Edge (two adjacent sites, <= 3 pins each): maximal correlation <= THETA_E, constant <= 1/(1 - THETA_E). Path of three: the middle site is a bridge with S <= SIG1^2. 2 x 2:
 THETA_E=F(6945,10000)
 n_edge=[edge_theta(THETA_E**2,pins)for pins in range(4)]
 C_EDGE=1/(1-THETA_E)
 R_PATH=2*C_EDGE*(SIG1+1)/2  # middle site; the end sites have half of it
 R_SQUARE=R_PATH*(SIG1**2+1)/2
 R_BASE=max(F(1),C_EDGE,R_SQUARE)
 print(f"NEW BASE: edge boxes {n_edge}, C_EDGE = {float(C_EDGE):.5f}, R_BASE = {R_BASE} ({float(R_BASE):.5f}); was 126",flush=True)
 # NEW PASS 5 (README section T). Pass 5 starts from pinned rectangles of width <= W5 = 6 (cap of pass 3: bridge 5 + stride 1) and height <= 2. [README L]
 W5=6
 c5_int=floor(C5/2)
 E_C5_HALF=E_UP**c5_int*series_hi(C5/2-c5_int,20)  # > e^(C5/2)
 INV5=(E_C5_HALF+1)/2
 # NEW WEIGHTED PASS 5 (README section W, trees chosen by column generation: README section CG).
 TH5=1-1/INV5  # >= theta = 1 - 2/(e^(C5/2) + 1), since INV5 >= (e^(C5/2) + 1)/2
 check(0<TH5<1,"weighted pass 5: theta bound")
 L5=1-TH5*TH5  # <= 1 - theta^2 (theta >= 0)
 W_DEN=10**12  # rounding grid: m(t) rounded down, vector entries rounded up
 T_DEN=1000
 def m_lo(t):
  # m(t) = t (1 - t)(1 - lambda^2) / M(t), M(t) = (1 + sqrt(D))/2, D = 1 - 4 t (1 - t)(1 - lambda^2); D, M increase with lambda.
  D=1-4*t*(1-t)*L5
  sD=F(isqrt(floor(D*W_DEN**2))+1,W_DEN)
  check(sD>=0 and sD*sD>=D,"weighted pass 5: sqrt upper bound")
  mt=F(floor(t*(1-t)*L5/((1+sD)/2)*W_DEN),W_DEN)
  check(0<mt<=t*(1-t)*L5/((1+sD)/2),"weighted pass 5: m(t) lower bound")
  return mt
 def up(x):
  return F(ceil(x*W_DEN),W_DEN)
 def tree_vec(tr,w):
  """Exact vector in V_w of a tree (Lemma W, W2)."""
  if tr=="b":
   check(w in(1,2),"tree: base width")
   return(R_BASE,)*w
  j,T,ta,tb=tr
  check(1<=j<=w-2 and 0<T<T_DEN,"tree: split")
  t=F(T,T_DEN)
  A,B,mt=tree_vec(ta,w-j),tree_vec(tb,j+1),m_lo(t)
  return tuple(up(((t*A[c-j]if c>=j else 0)+((1-t)*B[c]if c<=j else 0))/mt)for c in range(w))
 # --- float proposals ---
 l5f,base_f=float(L5),float(R_BASE)
 grid_f=[(T,T/T_DEN,(1-math.sqrt(1-4*T/T_DEN*(1-T/T_DEN)*l5f))/2)for T in range(1,T_DEN)]
 def oracle(q,w):
  """Cheapest tree for the prices q (float): min over trees of sum_col q[col] c[col]; children get the restricted prices."""
  if w<=2:
   return base_f*sum(q),"b"
  best=(float("inf"),None)
  for j in range(1,w-1):
   a,ta=oracle(q[j:],w-j)
   b,tb=oracle(q[:j+1],j+1)
   val,T=min(((t*a+(1-t)*b)/m,T)for T,t,m in grid_f)
   if val<best[0]:
    best=(val,(j,T,ta,tb))
  return best
 def minimax_float(M):
  # min over distributions pi of max_col (pi M), via max sum y s.t. M^T y <= 1, y >= 0 (dense simplex, Bland); returns pi and the prices
  k,w=len(M),len(M[0])
  sc=max(max(row)for row in M)
  M=[[x/sc for x in row]for row in M]
  T=[[M[i][c]for i in range(k)]+[1.0 if s==c else 0.0 for s in range(w)]+[1.0]for c in range(w)]
  obj=[-1.0]*k+[0.0]*(w+1)
  basis=[k+c for c in range(w)]
  for _ in range(10000):
   e=next((j for j in range(k+w)if obj[j]<-1e-11),None)
   if e is None:
    break
   best=None
   for r in range(w):
    if T[r][e]>1e-11:
     ratio=T[r][-1]/T[r][e]
     if best is None or ratio<best[0]-1e-15 or(abs(ratio-best[0])<=1e-15 and basis[r]<basis[best[1]]):
      best=(ratio,r)
   r=best[1]
   p=T[r][e]
   T[r]=[x/p for x in T[r]]
   for rr in range(w):
    if rr!=r and T[rr][e]!=0:
     f=T[rr][e]
     T[rr]=[a-f*b for a,b in zip(T[rr],T[r])]
   f=obj[e]
   obj=[a-f*b for a,b in zip(obj,T[r])]
   basis[r]=e
  y=[0.0]*k
  for r,bv in enumerate(basis):
   if bv<k:
    y[bv]=T[r][-1]
  sy,sq=sum(y),sum(obj[k:k+w])
  return[v/sy for v in y],[max(z,0.0)/sq for z in obj[k:k+w]]
 r5={1:R_BASE,2:R_BASE}
 split5={}
 for w in range(3,W5+1):
  trees,vecs,q=[],[],[1.0/w]*w
  for _ in range(60):
   val,tr=oracle(q,w)
   if vecs and val>=cur*(1-1e-7):
    break
   v=tree_vec(tr,w)
   for vv,mir in((v,0),(v[::-1],1)):  # W2 (b): mirror images
    if vv not in vecs:
     vecs.append(vv)
     trees.append((tr,mir))
   pi,q=minimax_float([[float(x)for x in vv]for vv in vecs])
   cur=max(sum(p*float(vv[c])for p,vv in zip(pi,vecs))for c in range(w))
  pq=[F(floor(max(p,0.0)*10**9),10**9)for p in pi]
  sq=sum(pq)
  check(sq>0 and all(p>=0 for p in pq),"weighted pass 5: convex weights")
  r5[w]=max(sum(p*vv[c]for p,vv in zip(pq,vecs))/sq for c in range(w))
  split5[w]=(len(vecs),sum(1 for p in pq if p))
  print(f"  width {w}: r = {float(r5[w] / R_BASE):.6f} R_BASE, trees (weight, mirrored, tree): " f"{[(str(p / sq), m, tr) for p, (tr, m) in zip(pq, trees) if p]}",flush=True)
 R5=max(r5.values())
 check(R5==r5[W5]and all(r5[w]>=R_BASE for w in r5),"pass 5: r(w) table")
 print(f"pass 5 by weighted two updates: INV5 = {float(INV5):.6f}, r(w)/R_BASE = " f"{ {w: round(float(r5[w] / R_BASE), 4) for w in r5} }, (vectors, support) {split5}",flush=True)
 # NEW STEPS (README section K). Telescoping over a side of length w with bridge width b and stride h takes ceil((w - b)/h) steps (#300677 section 5: "There are ceil((w-b)/h) <= w/h steps");
 B3,H3,B4,H4=5,1,1,1
 check(P_SIDE>B3 and Q_SIDE>B4 and 2*P_SIDE*ceil(F(B3+H3,H3))==12*P_SIDE and 2*Q_SIDE*ceil(F(B4+H4,H4))==4*Q_SIDE,"passes 3, 4: the cost of #329941 is 2 (w/h) ceil((b+h)/h) with these b, h")
 STEPS2=ceil(F(Y2-b2,h2))
 check(Y2>b2 and Y2>=Q_SIDE,"pass 2: sizes")
 STEPS3=ceil(F(P_SIDE-B3,H3))
 STEPS4=ceil(F(Q_SIDE-B4,H4))
 check(STEPS3<=F(P_SIDE,H3)and STEPS4<=F(Q_SIDE,H4),"step counts")
 check(W5==B3+H3,"width cap of pass 5 = b3 + h3")
 check(b2+1<=ALPHA_B*L0_EXP,"NEW TORUS: the gap bound F_T also covers bridges of width b2")
 scale=(2/S_STAR*TORUS*TILE*(2*STEPS2*ceil(F(b2+h2,h2)))*(2*STEPS3*ceil(F(B3+H3,H3)))*(2*STEPS4*ceil(F(B4+H4,H4)))*R5)  # NEW STAR (was 560/13 = 2/(13/280)) NEW TORUS (was 16) NEW TILING height Y2 instead of e^N_EXP NEW STEPS (was 12 * P_SIDE) NEW STEPS (was 4 * Q_SIDE) NEW PASS 5 (was 24 * R_BASE, with C5 in the power)
 power=R_LOSS+C2+C3+C4  # C5 enters through R5; the sizes X2, Y2 enter through STEPS3, STEPS2
 p_int=floor(power)
 p_frac=power-p_int
 inv_gap_hi=scale*(E_UP**p_int)*series_hi(p_frac,20)
 # NEW ROUNDING: three significant digits, rounded down: lo = mant * 10^-exp10 with 100 <= mant <= 999, mant * inv_gap_hi <= 10^exp10.
 exp10=ceil(math.log10(float(inv_gap_hi)))+3  # float only proposes; the exact loops below decide
 while 10**exp10<1000*inv_gap_hi:
  exp10+=1
 while 10**(exp10-1)>=1000*inv_gap_hi:
  exp10-=1
 mant=floor(F(10**exp10)/inv_gap_hi)
 check(1000<=mant<=9999,"four digits")
 lo_exact=F(mant,10**exp10)
 check(lo_exact*inv_gap_hi<=1,"final lower bound check")
 print(f"LOWER DATA: power={power} scale={scale} R_BASE={R_BASE} R5={R5} INV5={INV5} STEPS3={STEPS3} STEPS4={STEPS4} STEPS2={STEPS2} TILE={TILE} SIG1={SIG1} THETA_E={THETA_E} TORUS={TORUS} F_T={F_T} EPS_T={EPS_T} L0_EXP={L0_EXP} " f"inv_gap_hi~{float(inv_gap_hi):.6e}",flush=True)
 print(f"LOWER CONSTANTS: N_EXP={N_EXP} R_LOSS={R_LOSS} C1={C1} C2={C2} C3={C3} C4={C4} C5={C5} ALPHA_B={ALPHA_B} " f"J1={J1} J2={J2} L4B={L4B} S_STAR={S_STAR} lcr_open={lcr_open} lcr_free={lcr_free} osc_pw={osc_pw} osc_p5={osc_p5} osc_p7={osc_p7} osc_n5={osc_n5} osc_n3={osc_n3} osc_n2={osc_n2} osc_4n={osc_4n} h2={h2} b2={b2} P={P_SIDE} Q={Q_SIDE} W0={W0} W_p3_max={W_p3_max} C_T={C_T} J_T={J_T} Q_END={Q_END} Q_D={Q_D} M2={M2} KAPPA={KAPPA} B={B} X1={X1} Y1={Y1} X2={X2} Y2={Y2} z1={'/'.join(map(str, _z1))} z2={'/'.join(map(str, _z2))} z3={'/'.join(map(str, _z3))} z4={'/'.join(map(str, _z4))}",flush=True)
 histories.cache_clear()
 boxes.cache_clear()
 gc.collect()
 print(f"LOWER BOUND CERTIFIED: C1={float(C1):.2f}, C2={float(C2):.2f}, N=e^{N_EXP} (R_LOSS={float(R_LOSS):.2f}), " f"P={P_SIDE}, Q={Q_SIDE}, C3={float(C3):.4f}, C4={float(C4):.4f}, C5={float(C5):.4f} (pass 5: R5/R_BASE={float(R5 / R_BASE):.4f}), " f"power={float(power):.4f} => gamma >= {mant}e-{exp10}",flush=True,)
 return lo_exact,f"{mant}e-{exp10}"
# UPPER END:
import itertools
import math
import time
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
def ucheck(cond,msg=""):
 if not cond:
  raise RuntimeError("Upper-end check failed: "+msg)
UD=((1,0),(0,1),(-1,0),(0,-1))
GRID=1<<26
I63=(1<<63)-1
def ceil_grid(q):
 return math.ceil(F(q)*GRID)
# ---------- 1. exact spin-2 cluster algebra (count basis, metric 12/C(4,k)) ----------
BIN4=[1,4,6,4,1]
SITE=np.zeros((5,2,2,2,2),dtype=np.int64)
for _t in itertools.product((0,1),repeat=4):
 SITE[(sum(_t),)+_t]=1
EPS=np.array([[0,1],[-1,0]],dtype=np.int64)
MET=np.array([12,3,2,3,12],dtype=np.int64)
OPZ=np.diag(np.array([2,1,0,-1,-2],dtype=np.int64))
OPP=np.zeros((5,5),dtype=np.int64)
OPM=np.zeros((5,5),dtype=np.int64)
for _k in range(4):
 OPP[_k,_k+1]=_k+1
 OPM[_k+1,_k]=4-_k
P70=np.zeros((25,25),dtype=np.int64)  # 70 * projection onto total spin 4
for _a,_b,_c in itertools.product(range(5),repeat=3):
 _d=_a+_b-_c
 if 0<=_d<5:
  ucheck(70*BIN4[_a]*BIN4[_b]%math.comb(8,_a+_b)==0,"P70")
  P70[5*_a+_b,5*_c+_d]=70*BIN4[_a]*BIN4[_b]//math.comb(8,_a+_b)
_m2=np.kron(MET,MET)
ucheck((P70@P70==70*P70).all()and np.trace(P70)==9*70,"P70 projection")
ucheck(((_m2[:,None]*P70)==(_m2[:,None]*P70).T).all(),"P70 symmetric")
# P4 commutes with the total spin (all three generators):
for _o in(OPZ,OPP,OPM):
 _tot=np.kron(_o,np.eye(5,dtype=np.int64))+np.kron(np.eye(5,dtype=np.int64),_o)
 ucheck((P70@_tot==_tot@P70).all(),"P70 invariance")
def parity(p):
 return 1 if(p[0]+p[1])%2==0 else-1
def amax(a):
 return max(int(a.max()),-int(a.min()))
def ap1(op,v,i):
 return np.moveaxis(np.tensordot(op,v,axes=(1,i)),0,i)
def ap2(op,v,i,j):
 ucheck(amax(op)*amax(v)*25<I63,"ap2 range")
 t=np.moveaxis(v,(i,j),(0,1))
 sh=t.shape
 return np.moveaxis((op@t.reshape(25,-1)).reshape(sh),(0,1),(i,j))
B53=1<<53
def exact_dot(a,b):
 """a @ b for int64 matrices through BLAS."""
 ma,mb,n=max(amax(a),1),max(amax(b),1),a.shape[1]
 ucheck(ma*mb*n<I63,"exact_dot range")
 fb=b.astype(np.float64)
 if ma*mb*n<B53:
  return(a.astype(np.float64)@fb).astype(np.int64)
 k=(B53//(mb*n)).bit_length()-2
 ucheck(k>=8,"exact_dot split")
 base=1<<k
 lo=((a+base//2)%base)-base//2  # |lo| <= base/2
 return exact_dot((a-lo)//base,b)*base+(lo.astype(np.float64)@fb).astype(np.int64)
class Cluster:
 def __init__(s,sites):
  s.sites=list(sites)
  s.k=len(s.sites)
  s.ix={p:i for i,p in enumerate(s.sites)}
  letters=iter("abcdefghijklmnopqrstuvwxyz")
  leg={(i,d):next(letters)for i in range(s.k)for d in range(4)}
  inner,s.ext,extl=[],[],""
  for i,p in enumerate(s.sites):
   for d,(dx,dy)in enumerate(UD):
    q=(p[0]+dx,p[1]+dy)
    if q in s.ix:
     if d<2:
      inner.append(leg[i,d]+leg[s.ix[q],d+2])
    else:
     s.ext.append((p,q))
     extl+=leg[i,d]
  sub=["ABCDE"[i]+"".join(leg[i,d]for d in range(4))for i in range(s.k)]+inner
  s.psi=np.einsum(",".join(sub)+"->"+"ABCDE"[:s.k]+extl,*([SITE]*s.k+[EPS]*len(inner)),optimize="greedy").reshape((5,)*s.k+(-1,))
  s.n=len(s.ext)
  met=MET
  for _ in range(s.k-1):
   met=np.multiply.outer(met,MET)
  s.met=met.reshape(-1,1)
 def chi(s,e,op):  # 70 P_e [(-1)^x S_x + (-1)^y S_y] psi
  i,j=s.ix[e[0]],s.ix[e[1]]
  return ap2(P70,parity(e[0])*ap1(op,s.psi,i)+parity(e[1])*ap1(op,s.psi,j),i,j)
 def gram(s,a,b):
  a,b=a.reshape(5**s.k,-1),b.reshape(5**s.k,-1)
  ucheck(amax(a)*amax(b)*int(s.met.max())*5**s.k<I63,"gram range")
  return exact_dot(a.T,s.met*b)
 def term(s,e,f,mid):
  """(G, den):"""
  g=0
  for op,w in((OPZ,2),(OPP,1),(OPM,1)):
   a,b=s.chi(e,op),s.chi(f,op)
   if mid is not None:
    b=ap2(P70,b,s.ix[mid[0]],s.ix[mid[1]])
   h=w*s.gram(a,b)
   g=g+h
   ucheck(amax(h)<I63//8,"term range")
  return g+g.T,4*70**(2 if mid is None else 3)
 def classical(s,g):
  """2^n x 2^n form -> tensor in (1, eta) of the outer coherent directions (ferromagnetic sign convention)."""
  n=s.n
  t=g.reshape((2,)*(2*n)).transpose([x for l in range(n)for x in(l,n+l)]).reshape((4,)*n)
  w=np.array([[1,0,0,1],[0,1,1,0],[0,1,-1,0],[1,0,0,-1]],dtype=np.int64)
  for l in range(n):
   ucheck(2*amax(t)<I63,"pauli range")
   t=np.moveaxis(np.tensordot(w,t,axes=(1,l)),0,l)
  ny=np.zeros((4,)*n,dtype=np.int8)
  sg=np.ones((4,)*n,dtype=np.int8)
  for l in range(n):
   sh=[1]*n
   sh[l]=4
   ny=ny+np.array([0,0,1,0],dtype=np.int8).reshape(sh)
   sg=sg*np.array([1]+[parity(s.ext[l][0])]*3,dtype=np.int8).reshape(sh)
  ucheck(not t[ny%2==1].any(),"odd sigma^y")
  return t*sg*np.where(ny%4==2,-1,1)
# ---------- 2. classical O(3) tensors: site moments times 15 ----------
def moment15(idx):
 c=[idx.count(a)for a in(1,2,3)]
 if any(q%2 for q in c):
  return 0
 s=sum(c)
 return{0:15,2:5,4:3 if 4 in c else 1}[s]
ST=np.zeros((4,)*4,dtype=np.int64)
SX=np.zeros((4,)*4,dtype=np.int64)  # the same with one extra component n^x
for _i in itertools.product(range(4),repeat=4):
 ST[_i]=moment15(_i)
 SX[_i]=moment15(_i+(1,))
# lambda_1 = (3/5) dn + (2/5) delta_0 at a departed site:
SL=np.zeros((4,)*4,dtype=np.int64)
for _i in itertools.product(range(4),repeat=4):
 if sum(1 for q in _i if q)<=2:
  SL[_i]={0:15,2:3}.get(sum(1 for q in _i if q),0)if moment15(_i)else 0
def grow_order(have,todo):
 have,todo,out=set(have),list(todo),[]
 while todo:
  s=max(todo,key=lambda s:sum((s[0]+d[0],s[1]+d[1])in have for d in UD))
  out.append(s)
  have.add(s)
  todo.remove(s)
 return out
def exact_contract(t,ten,a,b):
 """Exact contraction;"""
 bound=amax(t)*int(np.abs(ten).sum(axis=tuple(b)).max())
 ucheck(bound<I63,"contraction range")
 kind=np.float64 if bound<B53 else np.int64  # integers held in float64 are below 2^53, so both conversions are exact
 return np.tensordot(t.astype(kind,copy=False),ten.astype(kind),axes=(a,b))
class Cut:
 """The classical tensor of a block with 12 legs as a product of two halves over the bonds of a cut, one factor per parity class."""
 def __init__(s,reg):
  s.reg=reg
  a=max(p[0]for p in reg.sites)+1
  s.half=[[p for p in reg.sites if p[0]<2],[p for p in reg.sites if p[0]==2]]if a==3 else[[p for p in reg.sites if p[1]<2],[p for p in reg.sites if p[1]>=2]]
  ucheck(sorted(s.half[0]+s.half[1])==sorted(reg.sites)and all(s.half),"cut")
  s.legs=[[l for l in reg.legs if l[0]in h]for h in s.half]
  s.bonds=[(p,q)for p in s.half[0]for q in s.half[1]if abs(p[0]-q[0])+abs(p[1]-q[1])==1]
  s.nb=len(s.bonds)
  klass=lambda n:sum((np.arange(4**n)[:,None]//4**np.arange(n)%4==a+1).sum(axis=1)%2<<a for a in range(3))
  s.cl=[klass(len(l))for l in s.legs]
  s.cb=klass(s.nb)
  s.order=[[growth_order(h[0],h)for h in s.half][k]for k in(0,1)]
  s.tables={}
 def table(s,odd):
  """rows, bonds, columns of the 8 classes and the addresses; odd:"""
  if odd not in s.tables:
   rk=[np.zeros(len(c),dtype=np.int64)for c in s.cl]
   sec,size,cnt,base=[],0,np.zeros(8,dtype=np.int64),np.zeros(8,dtype=np.int64)
   for c in range(8):  # c: class of the first half's legs;
    i,j,b=np.flatnonzero(s.cl[0]==c),np.flatnonzero(s.cl[1]==c),np.flatnonzero(s.cb==c^odd)
    rk[0][i],rk[1][j],cnt[c],base[c]=np.arange(len(i)),np.arange(len(j)),len(j),size
    sec.append((i,b,j,size))
    size+=len(i)*len(j)
   s.tables[odd]=sec,size,rk,cnt,base
  return s.tables[odd]
 def product(s,tens,odd=0):
  """entries (float64, exact integers) of the block with the site tensors tens; odd:"""
  M=[]
  for k in(0,1):
   t,legs=np.array(1,dtype=np.int64),[]
   for v in s.order[k]:
    t,legs=join_site(t,legs,v,tens[v])
   b=[q if k==0 else q[::-1]for q in s.bonds]
   M.append(np.ascontiguousarray(t.transpose([legs.index(l)for l in s.legs[k]+b]),dtype=np.float64).reshape(-1,4**s.nb))
   gl=s.cl[k][:,None]^s.cb[None,:]
   ucheck(not M[k][gl!=odd].any(),"parity classes")
  ucheck(max(amax(M[0]),1)*max(amax(M[1]),1)*4**s.nb*3**(s.reg.n//2)<B53,"exact float64 sums")
  sec,size,_,_,_=s.table(odd)
  f=np.empty(size)
  for i,b,j,o in sec:
   f[o:o+len(i)*len(j)]=(M[0][np.ix_(i,b)]@M[1][np.ix_(j,b)].T).reshape(-1)
  return f
 def address(s,L,axes):
  """addresses of the entries given by the matchings L (all with k pairs) and the axes (k x m array) of the pairs"""
  lid=[{l:i for i,l in enumerate(h)}for h in s.legs]
  _,_,rk,cnt,base=s.table(0)
  idx=[]
  for k in(0,1):
   n=len(s.legs[k])
   st=np.array([4**(n-1-lid[k][l])if l in lid[k]else 0 for l in s.reg.legs],dtype=np.int64)
   L_=np.array(L,dtype=np.int64)
   idx.append(((st[L_[:,:,0]]+st[L_[:,:,1]])@axes))
  c=s.cl[0][idx[0]]
  ucheck((c==s.cl[1][idx[1]]).all(),"parity classes of a matching")
  return(base[c]+rk[0][idx[0]]*cnt[c]+rk[1][idx[1]]).astype(np.int32)
def growth_order(first,sites):
 return[first]+grow_order([first],[p for p in sites if p!=first])
def join_site(t,legs,v,ten):
 """contract the tensor ten (axes in the order of UD) of the site v"""
 nb=[(v[0]+d[0],v[1]+d[1])for d in UD]
 a=[i for i,l in enumerate(legs)if l[1]==v]
 b=[nb.index(legs[i][0])for i in a]
 t=exact_contract(t,ten,a,b)
 return t,[l for i,l in enumerate(legs)if i not in a]+[(v,q)for i,q in enumerate(nb)if i not in b]
def grow(t,legs,sites,marked=()):
 """contract the tensors of further sites; legs are (site, neighbour) pairs."""
 for s in sites:
  nb=[(s[0]+d[0],s[1]+d[1])for d in UD]
  a=[i for i,l in enumerate(legs)if l[1]==s]
  b=[nb.index(legs[i][0])for i in a]
  t=exact_contract(t,SX if s in marked else ST,a,b)
  legs=[l for i,l in enumerate(legs)if i not in a]+[(s,q)for i,q in enumerate(nb)if i not in b]
 return t,legs
@lru_cache(None)
def matchings(n):
 def rec(l):
  if not l:
   yield()
   return
  yield from rec(l[1:])
  for t in range(1,len(l)):
   for r in rec(l[1:t]+l[t+1:]):
    yield((l[0],l[t]),)+r
 return sorted(rec(tuple(range(n))),key=len)
def d4():
 return[lambda p,m=m:(m[0]*p[0]+m[1]*p[1],m[2]*p[0]+m[3]*p[1])for m in((1,0,0,1),(0,-1,1,0),(-1,0,0,-1),(0,1,-1,0),(1,0,0,-1),(-1,0,0,1),(0,1,1,0),(0,-1,-1,0))]
class Region:
 """Rectangle R with outer legs;"""
 def __init__(s,a,b):
  s.sites=[(x,y)for x in range(a)for y in range(b)]
  s.legs=[(p,(p[0]+d[0],p[1]+d[1]))for p in s.sites for d in UD if(p[0]+d[0],p[1]+d[1])not in s.sites]
  s.n=n=len(s.legs)
  ucheck(len({q for _,q in s.legs})==n,"outer sites distinct")
  s.sym=[]
  for g in d4():
   im=[g(p)for p in s.sites]
   tx,ty=-min(p[0]for p in im),-min(p[1]for p in im)
   if{(p[0]+tx,p[1]+ty)for p in im}==set(s.sites):
    s.sym.append(lambda p,g=g,tx=tx,ty=ty:(g(p)[0]+tx,g(p)[1]+ty))
  lid={l:i for i,l in enumerate(s.legs)}
  s.lperm=[[lid[(g(p),g(q))]for p,q in s.legs]for g in s.sym]
  ms=matchings(n)
  ix={m:i for i,m in enumerate(ms)}
  s.orb=np.full(len(ms),-1)
  s.reps=[]
  perms=[[ix[tuple(sorted((lp[i],lp[j])if lp[i]<lp[j]else(lp[j],lp[i])for i,j in m))]for m in ms]for lp in s.lperm]
  for i in range(len(ms)):
   if s.orb[i]<0:
    for p in perms:
     s.orb[p[i]]=len(s.reps)
    s.reps.append(ms[i])
  s.bylen={}
  for m in ms:
   s.bylen.setdefault(len(m),[]).append(m)
  s.off={}
  st=[4**(n-1-l)for l in range(n)]
  for k,L in s.bylen.items():
   if k:
    s.off[k]=(np.array([[st[i]+st[j]for i,j in m]for m in L],dtype=np.int64)@np.array(list(itertools.product((1,2,3),repeat=k)),dtype=np.int64).T).astype(np.int32)
  t,legs=grow(np.array(1,dtype=np.int64),[],[s.sites[0]]+grow_order([s.sites[0]],s.sites[1:]))
  s.Z=s.vector(t,legs)
  ucheck(min(s.Z)>=0 and s.Z[0]>0,"Z >= 0")
 def release(s):
  """drop the large index tables (only `vector` needs them)."""
  s.off=s.bylen=s.orb=None
 def vector(s,t,legs):
  """sum over each orbit of matchings of the coefficient."""
  f=np.ascontiguousarray(t.transpose([legs.index(l)for l in s.legs])).reshape(-1)
  del t
  return s.orbit_sums(f)
 def orbit_sums(s,f,cut=None):
  """the same from the flat tensor f; with cut: from its entries in the form of Cut"""
  ucheck(amax(f)*3**(s.n//2)*8<I63,"coefficient range")  # sums below are in int64
  v=[f[:1].astype(np.int64)]
  for k,L in s.bylen.items():
   for a in range(0,len(L)if k else 0,2000):
    ad=s.off[k][a:a+2000]if cut is None else cut.address(L[a:a+2000],np.array(list(itertools.product((1,2,3),repeat=k)),dtype=np.int64).T)
    v.append(f[ad].astype(np.int64).sum(axis=1))
  ucheck(next(iter(s.bylen))==0,"empty matching first")
  out=np.zeros(len(s.reps),dtype=np.int64)
  np.add.at(out,s.orb,np.concatenate(v))  # at most 8 matchings per orbit
  return out.tolist()
 def quantum(s,sites,ops):
  """ops: list of (coef Fraction, e, f, mid). Returns Fraction vector:"""
  cl=Cluster(sites)
  rest=[r for r in s.sites if r not in cl.ix]
  kap=cluster_scale(cl)
  tot=[F(0)]*len(s.reps)
  for c,e,f,mid in ops:
   g,den=cl.term(e,f,mid)
   t=cl.classical(g)
   gc=int(np.gcd.reduce(t.reshape(-1)))
   t=t//max(gc,1)
   base,acc,scale=1<<24,[0]*len(s.reps),1
   while True:  # signed limbs keep every contraction inside int64
    lo=((t+base//2)%base)-base//2 if amax(t)>=base//2 else t
    v=s.vector(*grow(lo,list(cl.ext),grow_order(cl.sites,rest)))
    acc=[x+scale*y for x,y in zip(acc,v)]
    t=(t-lo)//base
    scale*=base
    if not t.any():
     break
   fac=F(c)*gc/(den*kap)
   tot=[x+fac*y for x,y in zip(tot,acc)]
  return tot
 def pair(s,i,j):
  """n_i . n_j:"""
  t,legs=grow(np.array(1,dtype=np.int64),[],[s.sites[0]]+grow_order([s.sites[0]],s.sites[1:]),(i,j))
  return[3*x for x in s.vector(t,legs)]
def cluster_scale(cl):
 """<psi|psi> of a cluster equals kappa times the classical weight tensor (15 per site);"""
 t=cl.classical(cl.gram(cl.psi,cl.psi))
 c,legs=grow(np.array(1,dtype=np.int64),[],[cl.sites[0]]+grow_order([cl.sites[0]],cl.sites[1:]))
 c=c.transpose([legs.index(l)for l in cl.ext]).astype(np.int64)
 a,b=int(t.reshape(-1)[0]),int(c.reshape(-1)[0])
 g=math.gcd(a,b)
 a,b=a//g,b//g
 ucheck(amax(t)*b<I63 and amax(c)*a<I63 and(t*b==c*a).all(),"quantum/classical dictionary")
 return F(a,b)
# ---------- 3. trail sums: integer supersolutions for walks with finite memory ----------
@lru_cache(None)
def automaton(m):
 ids,L,suc,rev={((0,0),):0},[((0,0),)],[],[]
 for h in L:
  used={frozenset(e)for e in itertools.pairwise(h)}
  row=[]
  for d in UD:
   if frozenset(((0,0),d))in used:
    row.append(-1)
    continue
   nh=[(0,0)]+[(p[0]-d[0],p[1]-d[1])for p in h]
   while len(nh)>1 and len(nh)-1+abs(nh[-1][0])+abs(nh[-1][1])>m:
    nh.pop()
   nh=tuple(nh)
   if nh not in ids:
    ids[nh]=len(L)
    L.append(nh)
   row.append(ids[nh])
  suc.append(row)
  rev.append((0,0)in h[1:])
 return np.array(suc),np.array(rev)
def walk_sums(target,removed,m,R,centre,absorb):
 """Integer P/GRID >= sum of trail weights from each site (fresh history) to target, in the plane minus `removed`."""
 suc,rev=automaton(m)
 ns,side=len(rev),2*R+1
 def idx(p):
  x,y=p[0]-centre[0],p[1]-centre[1]
  ucheck(abs(x)<R and abs(y)<R,"strictly inside the box")
  return(x+R)*side+y+R
 X,Y=(g.ravel()for g in np.meshgrid(np.arange(-R,R+1),np.arange(-R,R+1),indexing="ij"))
 w=np.where(rev,ceil_grid(F(1,5)),ceil_grid(F(1,3))).astype(np.int64)
 dead,tg=[idx(r)for r in removed],idx(target)
 src=np.zeros((side*side,ns),dtype=np.int64)
 src[tg]=GRID if absorb else w
 steps=[]
 for d in UD:
  nx,ny=np.clip(X+d[0],-R,R),np.clip(Y+d[1],-R,R)
  inward=((X==R)&(d[0]==-1))|((X==-R)&(d[0]==1))|((Y==R)&(d[1]==-1))|((Y==-R)&(d[1]==1))
  steps.append(((nx+R)*side+ny+R,np.flatnonzero(inward)))
 cols=[(np.flatnonzero(suc[:,j]>=0),suc[suc[:,j]>=0,j])for j in range(4)]
 def apply(P,ww,one):
  Q=np.zeros_like(P)
  for(to,inn),(c,sj)in zip(steps,cols):
   V=P[to]
   V[inn]=np.maximum(V[inn],P[inn])
   Q[:,c]+=ww[c]*V[:,sj]
  if one:
   Q=(Q+GRID-1)//GRID
  if absorb:
   Q[tg]=0
  Q+=src if one else src/GRID
  Q[dead]=0
  return Q
 P=np.zeros((side*side,ns))  # float proposal (never trusted)
 wf=w/GRID
 for _ in range(3000):
  Q=apply(P,wf,False)
  dl=float(np.abs(Q-P).max())
  P=Q
  if dl<1e-8:
   break
 P=np.ceil(P*GRID*(1+1e-6)).astype(np.int64)+16
 P[dead]=0
 for _ in range(400):  # integer verification of P >= src + ceil(sum w P')
  ucheck(int(P.min())>=0 and int(P.max())<=64*GRID,"walk range")
  Q=apply(P,w,True)
  if(Q<=P).all():
   break
  P=np.maximum(P,Q)
 else:
  raise RuntimeError("walk supersolution failed")
 return lambda p:int(P[idx(p),0])
TAIL=1  # grid units (1/2^26) added to every sum for trails of length >= 10^5 - 100 on the torus, L >= 10^5
ucheck(F(162)*F(79,81)**((10**5-100)//4)<F(1,GRID),"winding tail")
# ---------- 4. the structure factor by reflection positivity (README 2d) ----------
def tilted_mass(m,lam0,eps):
 """Exact check that the memory-m walk sums with weights 1/3 (fresh) and 1/5 (remembered site), tilted by lam0^(-dy), contract:"""
 suc,rev=automaton(m)
 lam0,eps=F(lam0),F(eps)
 w=np.where(rev,1/5,1/3)
 tilt=[F(1),1/lam0,F(1),lam0]
 f=np.ones(len(rev))
 for _ in range(300):  # float proposal: power iteration of the tilted sums
  g=np.zeros(len(rev))
  for j in range(4):
   c=suc[:,j]>=0
   g[c]+=w[c]*float(tilt[j])*f[suc[c,j]]
  f=g/g.max()
 f=np.maximum(np.rint(f*(1<<24)),1).astype(np.int64)
 den=lam0.numerator*lam0.denominator
 ti=[int(x*den)for x in tilt]
 ucheck(all(F(a,den)==b for a,b in zip(ti,tilt))and 0<lam0<1,"tilt")
 ucheck(4*5*max(ti)*int(f.max())<I63 and 15*den*int(f.max())<I63//eps.denominator,"mass range")
 g=np.zeros(len(rev),dtype=np.int64)
 for j in range(4):
  c=suc[:,j]>=0
  g[c]+=np.where(rev,3,5)[c]*ti[j]*f[suc[c,j]]  # 15 * weight
 ucheck((g*eps.denominator<=15*den*f*(eps.denominator-eps.numerator)).all(),"walks decay")
 return F(int(f[0]))/(eps*int(f.min()))
def bernstein_nonneg(P,x0,x1,y0,y1,depth=14):
 """Exact proof that the polynomial sum P[i][j] x^i y^j (rationals) is > 0 on [x0, x1] x [y0, y1]:"""
 n,m=len(P)-1,len(P[0])-1
 def shift(row,a,h):  # coefficients of q(a + h u)
  d=len(row)-1
  out=[F(0)]*(d+1)
  for i,c in enumerate(row):
   for k in range(i+1):
    out[k]+=c*math.comb(i,k)*a**(i-k)*h**k
  return out
 def bern(row):
  d=len(row)-1
  return[sum(F(math.comb(i,k),math.comb(d,k))*row[k]for k in range(i+1))for i in range(d+1)]
 Q=[bern(shift(r,F(y0),F(y1)-F(y0)))for r in P]
 Q=[list(c)for c in zip(*[bern(shift(list(c),F(x0),F(x1)-F(x0)))for c in zip(*Q)])]
 den=math.lcm(*(q.denominator for r in Q for q in r))
 Q=[[int(q*den)for q in r]for r in Q]  # integers; the splits below multiply by 2^degree
 def split(row):  # de Casteljau at 1/2, all entries scaled by 2^degree
  d=len(row)-1
  cur,left,right=list(row),[row[0]<<d],[row[-1]<<d]
  for k in range(1,d+1):
   cur=[a+b for a,b in itertools.pairwise(cur)]
   left.append(cur[0]<<(d-k))
   right.append(cur[-1]<<(d-k))
  return left,right[::-1]
 todo,count=[(Q,0,0)],0
 while todo:
  q,a,b=todo.pop()
  count+=1
  if min(min(r)for r in q)>0:
   continue
  ucheck(min(q[0][0],q[0][-1],q[-1][0],q[-1][-1])>0 and a+b<2*depth and count<200000,"polynomial positivity")
  if n and(a<=b or not m):
   parts=[split(list(c))for c in zip(*q)]
   todo+=[([list(r)for r in zip(*[p[k]for p in parts])],a+1,b)for k in(0,1)]
  else:
   parts=[split(r)for r in q]
   todo+=[([p[k]for p in parts],a,b+1)for k in(0,1)]
 return count
def cheb(n):
 """integer coefficients of T_0 .. T_n"""
 T=[[1],[0,1]]
 while len(T)<=n:
  a=[0]+[2*c for c in T[-1]]
  for i,c in enumerate(T[-2]):
   a[i]-=c
  T.append(a)
 return T[:n+1]
def structure_certificate(alpha,a,lam0,tau,eps,m=8):
 """README 2d. alpha: rationals alpha_0..alpha_X; a: dict (x, y) -> rational, x, y >= 0."""
 mult=lambda x:1 if x==0 else 2
 lam0,tau,L=F(lam0),F(tau),10**5
 ucheck(0<lam0<tau<1,"order")
 delta=F(1,10**5)
 X,Yd=max(len(alpha)-1,max(x for x,_ in a)),max(y for _,y in a)
 # (i) (1 + t) - (1 - t) sum mult alpha_x t^x - delta (1 - t) > 0 on [0, tau]
 p=[F(0)]*(len(alpha)+1)
 p[0],p[1]=1-delta,1+delta
 for x,v in enumerate(alpha):
  p[x]-=mult(x)*v
  p[x+1]+=mult(x)*v
 n1=bernstein_nonneg([p],0,1,0,tau)
 # (ii) A(c) (1 + s) - (1 - s) sum mult mult a(x, y) T_x(c) s^y - delta (1 - s) > 0 on [-1, 1] x [0, tau]
 T=cheb(X)
 Q=[[F(0)]*(Yd+2)for _ in range(X+1)]
 Q[0][0]-=delta
 Q[0][1]+=delta
 for x,v in enumerate(alpha):
  for i,c in enumerate(T[x]):
   Q[i][0]+=mult(x)*v*c
   Q[i][1]+=mult(x)*v*c
 for(x,y),v in a.items():
  for i,c in enumerate(T[x]):
   Q[i][y]-=mult(x)*mult(y)*v*c
   Q[i][y+1]+=mult(x)*mult(y)*v*c
 n2=bernstein_nonneg(Q,-1,1,0,tau)
 # finite torus: the terms t^(L-y) and the spectrum above tau
 sa,sq=sum(mult(x)*abs(v)for x,v in enumerate(alpha)),sum(mult(x)*mult(y)*abs(v)for(x,y),v in a.items())
 ucheck(max(X,Yd)<=20,"short range")
 small=lambda q,k,bound:ucheck(float(k)*math.log2(q)*(1-1e-9)+1<math.log2(bound),"torus corrections")
 small(tau,L-20,float(delta)/(4/(1-tau)+float(sa+sq))/(2+float(sa)))
 K=tilted_mass(m,lam0,eps)
 # eta = (2 L sa + 2 sa + 2 sq) 2 K (lam0 / tau)^(L/2), decreasing in L for L >= 10^5
 r=lam0/tau
 ucheck(L*(1-r)>4,"decreasing in L")
 small(r,L//2,2.0**-100/float((2*L*sa+2*sa+2*sq)*2*K))
 print(f"UPPER structure factor certificate: {n1} + {n2} pieces, walks contract at rate {float(lam0)}, spectrum cut {float(tau)}",flush=True)
 return F(1,1<<100)
# ---------- 5. exterior coefficients ----------
def exterior_box(reg,m,R,line,turn,dmax,l1,l2):
 """integer numerators over GRID**k:"""
 n,legs=reg.n,reg.legs
 ctr=(max(p[0]for p in reg.sites)//2,max(p[1]for p in reg.sites)//2)
 seen,U={},{}
 for j in range(n):
  o=min(lp[j]for lp in reg.lperm)
  if o not in seen:
   seen[o]=walk_sums(legs[o][1],reg.sites,m,R,ctr,False)
 for i in range(n):
  for j in range(i+1,n):
   v=[]
   for a,b in((i,j),(j,i)):
    lp=next(q for q in reg.lperm if q[b]in seen)
    v.append(seen[lp[b]](legs[lp[a]][1])+TAIL)
   U[i,j]=min(v)
 sites=set(reg.sites)
 fl=lambda q:math.floor(F(q)*GRID)
 wl,wt=F(line),F(turn)
 # explicit trails; weights kept as integers over GRID, rounded down
 il,it_,i5=fl(wl),fl(wt),fl(F(1,5))
 single,paths={},{}
 out_ix={q:i for i,(_,q)in enumerate(legs)}
 for i,(p,q)in enumerate(legs):
  acc,vis,used={},{},set()
  def go(s,back,l,w,simple,tr):
   if not vis.get(s):
    if s in out_ix:
     acc[out_ix[s]]=acc.get(out_ix[s],0)+w
     if simple and l<=l2 and out_ix[s]>i:
      paths.setdefault((i,out_ix[s]),[]).append((frozenset(tr+(s,)),w))
   else:
    simple=False
   if l==l1:
    return
   first=not vis.get(s)
   vis[s]=vis.get(s,0)+1
   for d in UD:
    t=(s[0]+d[0],s[1]+d[1])
    e=frozenset((s,t))
    if t in sites or e in used:
     continue
    used.add(e)
    go(t,d,l+1,w*((il if d==back else it_)if first else i5)//GRID,simple,tr+(s,))
    used.remove(e)
   vis[s]-=1
  go(q,(q[0]-p[0],q[1]-p[1]),0,GRID,True,())
  single[i]=acc
 lo1={}
 for i,j in U:
  a,b=legs[i][1],legs[j][1]
  v=max(single[i].get(j,0),single[j].get(i,0))//3
  if abs(a[0]-b[0])+abs(a[1]-b[1])==1:
   v=max(v,fl(F(1,9)))
  lo1[i,j]=v
 allv=sorted({v for L in paths.values()for s,_ in L for v in s})
 bit={v:k for k,v in enumerate(allv)}
 words=len(allv)//62+1
 arr={}
 for k,L in paths.items():
  L.sort(key=lambda z:-z[1])
  M=np.zeros((len(L),words),dtype=np.int64)
  for r,(s,_)in enumerate(L):
   for v in s:
    M[r,bit[v]//62]|=1<<(bit[v]%62)
  arr[k]=M,np.array([w for _,w in L],dtype=np.int64)
 term=(1+dmax/5)/(1+dmax/3)
 lo,hi=[],[]
 for q in reg.reps:
  h=math.prod(U[p]for p in q)
  l=0
  if len(q)==0:
   l=1
  elif len(q)==1:
   h=min(h,ceil_grid(F(1,3)))
   l=lo1[q[0]]
  elif len(q)==2 and q[0]in arr and q[1]in arr:
   (A,wa),(B,wb)=arr[q[0]],arr[q[1]]
   dis=np.ones((len(wa),len(wb)),dtype=bool)
   for z in range(words):
    dis&=(A[:,None,z]&B[None,:,z])==0
   sb=[int(x)for x in(dis*(wb[None,:])).sum(axis=1)]
   l=math.floor(term/9*sum(int(x)*y for x,y in zip(wa,sb)))
  ucheck(0<=l<=h,"box order")
  lo.append(l)
  hi.append(h)
 return(lo,hi),U
# ---------- 5b. [README 3a]
LATTICE=((1,0,0,1),(0,-1,1,0),(-1,0,0,-1),(0,1,-1,0),(1,0,0,-1),(-1,0,0,1),(0,1,1,0),(0,-1,-1,0))
BW,BO=64,20  # bitboards: the site (x, y), -20 <= x, y < 40, is the bit x + 20 + 64 (y + 20);
PSITE=sum(1<<(x+BW*y)for x in range(3)for y in range(3)if(x,y)!=(1,1))
PHOR=sum(1<<(x+1+BW*y)for x in range(-1,3)for y in range(3))
PVER=sum(1<<(x+BW*(y+1))for x in range(3)for y in range(-1,3))
UP60=1<<60
FINE=1<<50  # unit of the trail weights
def state_decode(key):
 """block state (removed edges at the 9 sites, visited ring sites) -> sets in block coordinates, centre (1, 1)"""
 cut={((x,y),(x+1,y))for x in range(-1,3)for y in range(3)if key[0]>>(x+1+BW*y)&1}
 cut|={((x,y),(x,y+1))for x in range(3)for y in range(-1,3)if key[1]>>(x+BW*(y+1))&1}
 return cut,{(x,y)for x in range(3)for y in range(3)if key[2]>>(x+BW*y)&1}
def state_encode(cut,marks):
 h=v=0
 for p,q in cut:
  a,b=min(p,q),max(p,q)
  if b[0]>a[0]:
   h|=1<<(a[0]+1+BW*a[1])
  else:
   v|=1<<(a[0]+BW*(a[1]+1))
 return h,v,sum(1<<(x+BW*y)for x,y in marks)
def state_images(key):
 """the images of a state under the 8 symmetries about the centre, each with the images of the four directions"""
 cut,marks=state_decode(key)
 out=[]
 for m in LATTICE:
  g=lambda p,m=m:(1+m[0]*(p[0]-1)+m[1]*(p[1]-1),1+m[2]*(p[0]-1)+m[3]*(p[1]-1))
  im=state_encode({(g(p),g(q))for p,q in cut},{g(p)for p in marks})
  out.append((im,[UD.index((m[0]*d[0]+m[1]*d[1],m[2]*d[0]+m[3]*d[1]))for d in UD]))
 return out
class StateWeights:
 """Exact lower bounds (integers / GRID) of the step weights at a fresh site for chosen block states."""
 def __init__(s,A,U):
  ms=matchings(A.n)
  s.A=A
  ucheck(len(ms[0])==0,"empty matching first")
  s.hi=[UP60]  # upper ends in units of 2^-60, rounded up
  for q in ms[1:]:
   h=math.prod(U[p]for p in q)
   if len(q)==1:
    h=min(h,ceil_grid(F(1,3)))
   s.hi.append(-((-h*UP60)//GRID**len(q)))
  s.hif=np.array(s.hi,dtype=np.float64)/UP60
  s.table={}
  # addresses with the first pair along x only:
  s.cut=Cut(A)
  axes=lambda k:np.array(list(itertools.product((1,),*[(1,2,3)]*(k-1))),dtype=np.int64).T
  s.off={k:s.cut.address(L,axes(k))for k,L in A.bylen.items()if k}
 def contract(s,cut,marks):
  """coefficient vector of the block with the edges `cut` removed and the sites `marks` carrying lambda_1"""
  cut={frozenset(e)for e in cut}
  tens={}
  for v in s.A.sites:
   nb=[(v[0]+d[0],v[1]+d[1])for d in UD]
   gone=[k for k in range(4)if frozenset((v,nb[k]))in cut]
   ucheck(v not in marks or gone,"lambda_1 with at most three edges")  # so no fourth moments are needed
   ten=(SL if v in marks else ST).copy()
   for k in gone:  # a removed edge or leg carries only the constant term
    np.moveaxis(ten,k,0)[1:]=0
   tens[v]=ten
  f=s.cut.product(tens)  # 3^6 times an entry is below 2^53: the float64 sums are exact;
  return np.rint(np.concatenate([f[:1]]+[3*f[s.off[k]].sum(axis=1)for k in range(1,s.A.n//2+1)])).astype(np.int64)
 def add(s,key):
  """compute the weights of one state and store them for all its images"""
  cut,marks=state_decode(key)
  c=(1,1)
  ucheck(c not in marks and any(c in e for e in cut),"fresh centre with its entry edge removed")
  za=s.contract(cut,marks)
  ucheck(int(za.min())>=0 and za[0]>0,"positive denominator")
  zaf=za.astype(np.float64)
  w=[]
  for d in UD:
   e=(c,(1+d[0],1+d[1]))
   if e in cut or e[::-1]in cut:
    w.append(0)
    continue
   zb=s.contract(cut|{e},marks|{c})
   zbf=zb.astype(np.float64)
   a,b=0.0,1.0  # float proposal of the minimal ratio (never trusted)
   for _ in range(45):
    v=(a+b)/2
    r=zbf-v*zaf
    if r[0]+float(np.minimum(r[1:],0)@s.hif[1:])>=0:
     a=v
    else:
     b=v
   W=math.floor(a/3*GRID)-2
   # (1/3) sum b zb / sum b za >= W / GRID <=> sum b (GRID zb - 3 W za) >= 0 for all b in the box
   ucheck(0<W<GRID,"weight range")
   neg=np.flatnonzero(zbf*GRID-3.0*W*zaf<1e-6*GRID*(zbf+zaf))  # contains every negative coefficient
   r=[GRID*x-3*W*y for x,y in zip(zb[neg].tolist(),za[neg].tolist())]
   r0=GRID*int(zb[0])-3*W*int(za[0])
   ucheck(r0>0 and r0*UP60+sum(x*s.hi[i]for i,x in zip(neg.tolist(),r)if x<0)>=0,"step weight")
   w.append(W)
  for im,perm in state_images(key):
   x=[0]*4
   for j in range(4):
    x[perm[j]]=w[j]
   s.table[im]=x
def exterior_trails(reg,leg,limit,table,wl,wt,stats=None,simple=None):
 """Trails outside the block from the outer site of `leg` (entered through the leg). [README 3a]"""
 p,q=reg.legs[leg]
 ucheck(limit<17 and all(-1<=c<=4 for _,o in reg.legs for c in o),"inside the bitboard")
 site=lambda o:1<<(o[0]+BO+BW*(o[1]+BO))
 out={site(o):i for i,(_,o)in enumerate(reg.legs)}
 acc=[0]*reg.n
 # least number of steps from a position to another outer site:
 span=limit+6
 far={x+BO+BW*(y+BO):min(abs(x-o[0])+abs(y-o[1])for _,o in reg.legs if o!=(x,y))for x in range(-span,span+1)for y in range(-span,span+1)}
 hor=ver=0
 for x,y in reg.sites:  # the edges of the block are absent
  hor|=site((x,y))|site((x-1,y))
  ver|=site((x,y))|site((x,y-1))
 i5=GRID//5
 def go(b,pos,back,left,w,u,hor,ver,seen,twice,near):
  fresh=not seen&b
  if fresh and seen:
   i=out.get(b)
   if i is not None:
    acc[i]+=w
    if simple is not None and not twice and i>leg:
     simple.setdefault((leg,i),[]).append((seen|b,near,w,u))
  if not left or(stats is None and far[pos]>left):
   return
  ww=None
  if fresh:
   s=pos-1-BW  # the lower left corner of the 3 x 3 block around the site
   if not(twice>>s)&PSITE:
    key=((hor>>(s-1))&PHOR,(ver>>(s-BW))&PVER,(seen>>s)&PSITE)
    ww=table.get(key)
    if stats is not None:
     stats[key]=stats.get(key,0)+w
    if ww is not None:
     near|=PSITE<<s
   seen|=b
  else:
   twice|=b
  for j in range(4):
   if j==0:
    e,h,nb,np_=b,True,b<<1,pos+1
   elif j==1:
    e,h,nb,np_=b,False,b<<BW,pos+BW
   elif j==2:
    e,h,nb,np_=b>>1,True,b>>1,pos-1
   else:
    e,h,nb,np_=b>>BW,False,b>>BW,pos-BW
   if(hor if h else ver)&e:
    continue
   g=(wl if j==back else wt)if fresh else i5
   v=g if ww is None else ww[j]
   go(nb,np_,j,left-1,w*v//GRID,u*g//GRID,hor|e if h else hor,ver if h else ver|e,seen,twice,near)
 go(site(q),q[0]+BO+BW*(q[1]+BO),UD.index((q[0]-p[0],q[1]-p[1])),limit,FINE,FINE,hor,ver,0,0,0)
 return acc
def leg_classes(reg):
 return sorted({min(lp[j]for lp in reg.lperm)for j in range(reg.n)})
def choose_states(reg,wl,wt,count,limit=10):
 """the `count` most frequent block states (up to symmetry) of the trails of at most `limit` edges;"""
 st,tot={},{}
 for i in leg_classes(reg):
  exterior_trails(reg,i,limit,{},wl,wt,stats=st)
 for k,v in st.items():
  c=min(im for im,_ in state_images(k))
  tot[c]=tot.get(c,0)+v
 return sorted(tot,key=lambda c:(-tot[c],c))[:count]
def improve_box(reg,box,U,line,turn,dmax,count,l1,l2):
 """better lower ends for one pair and for two pairs of legs of the 3 x 3 block (README 2, 3a)"""
 lo,hi=list(box[0]),list(box[1])
 wl,wt=math.floor(F(line)*GRID),math.floor(F(turn)*GRID)
 W=StateWeights(reg,U)
 for key in choose_states(reg,wl,wt,count):
  W.add(key)
 acc={i:exterior_trails(reg,i,l1,W.table,wl,wt)for i in leg_classes(reg)}
 paths={}
 for i in range(reg.n):
  exterior_trails(reg,i,l2,W.table,wl,wt,simple=paths)
 words=60*BW//62+1
 split=lambda v:[(v>>(62*k))&((1<<62)-1)for k in range(words)]
 col=lambda L,k:np.array([z[k]for z in L],dtype=np.int64)
 arr={k:(np.array([split(z[0])for z in L],dtype=np.int64),np.array([split(z[1])for z in L],dtype=np.int64),col(L,2),col(L,3))for k,L in paths.items()}
 def both(x,y):
  """sum over vertex-disjoint T1 in x, T2 in y of w(T1) w(T2);"""
  (S1,_,w1,_),(S2,N2,w2,u2)=arr[x],arr[y]
  dis,far=np.ones((len(w1),len(w2)),dtype=bool),np.ones((len(w1),len(w2)),dtype=bool)
  for z in range(words):
   if S1[:,z].any():
    dis&=(S1[:,None,z]&S2[None,:,z])==0
    far&=(S1[:,None,z]&N2[None,:,z])==0
  g=np.where(dis,np.where(far,np.maximum(w2,u2)[None,:],u2[None,:]),0).sum(axis=1)
  return sum(int(a)*int(b)for a,b in zip(w1,g))
 term=(1+dmax/5)/(1+dmax/3)
 for n,q in enumerate(reg.reps):
  if len(q)==1:
   lo[n]=max(lo[n],max(acc[lp[a]][lp[b]]for lp in reg.lperm for a,b in(q[0],q[0][::-1])if lp[a]in acc)*GRID//(3*FINE))
  elif len(q)==2 and q[0]in arr and q[1]in arr:
   lo[n]=max(lo[n],math.floor(term/9*max(both(q[0],q[1]),both(q[1],q[0]))*GRID**2/FINE**2))
  ucheck(0<=lo[n]<=hi[n],"box order")
 return lo,hi
def box_max_ok(reg,lo,hi,x,v):
 """exact: sum b_pi (x_pi - v Z_pi) <= 0 for all b in the box."""
 s=F(0)
 den=[GRID**len(q)for q in reg.reps]
 acc={}
 for q,l,h,a,z,d in zip(reg.reps,lo,hi,x,reg.Z,den):
  r=a-v*z
  acc[d]=acc.get(d,F(0))+r*(h if r>0 else l)
 for d,a in acc.items():
  s+=a/d
 return s<=0
def box_max_float(reg,lo,hi,x):
 g=[float(GRID)**len(q)for q in reg.reps]
 l=np.array([a/b for a,b in zip(lo,g)])
 h=np.array([a/b for a,b in zip(hi,g)])
 x=np.array([float(a/reg.Z[0])for a in x])
 z=np.array([float(F(a,reg.Z[0]))for a in reg.Z])
 a,b=-100.0,100.0
 for _ in range(70):
  v=(a+b)/2
  r=x-v*z
  if float(np.where(r>0,h,l)@r)>0:
   a=v
  else:
   b=v
 return b
# ---------- 6. the certificate ----------
def combine(*terms):
 out=[F(0)]*len(terms[0][1])
 for c,v in terms:
  out=[a+c*b for a,b in zip(out,v)]
 return out
def upper_data(m_step=8,m_ext=8,n_states=60,l_pair=16,l_two=12):
 """Everything that does not depend on (lam, t):"""
 T0=time.time()
 say=lambda*a:print(f"UPPER [{time.time() - T0:6.1f}s]",*a,flush=True)
 # correlations across a deleted site, in every subgraph: c opposite, d perpendicular
 hit=walk_sums((1,0),[(0,0)],m_step,11,(0,0),True)
 c,d=F(hit((-1,0))+TAIL,GRID),F(hit((0,1))+TAIL,GRID)
 ucheck(c<=d,"c <= d")
 def step(x,y):
  ucheck(1+(x+y)/3<F(5,3),"A < 5/3")
  return(1+x/5)/(3*(1+(x+y)/3))
 line,turn=step(c,2*d),step(d,c+d)
 say(f"c<={float(c):.6f} d<={float(d):.6f} weights line {float(line):.6f} turn {float(turn):.6f}")
 B=Region(2,4)
 boxB,_=exterior_box(B,m_ext,9,line,turn,d,10,8)
 xb0,xb1,yb1,yb0=(0,1),(0,0),(0,2),(0,3)
 V={"I4":B.quantum([xb0,yb1,xb1,yb0],[(F(2),(xb0,xb1),(yb1,yb0),(xb0,yb1))])}
 V["B"]={(0,3):B.pair((0,0),(0,3)),(1,3):B.pair((0,0),(1,3))}
 say("2 x 4 block",len(B.reps))
 A=Region(3,3)
 boxA,UA=exterior_box(A,m_ext,9,line,turn,d,4,3)
 boxA=improve_box(A,boxA,UA,line,turn,d,n_states,l_pair,l_two)
 say("3 x 3 block and its exterior box",len(A.reps))
 # e0 = (x0, y0);
 x0,y0=(1,1),(1,2)
 e0=(x0,y0)
 pairs=[(4,(x0,(2,1)),(x0,(2,1))),(2,(x0,(1,0)),(x0,(1,0))),(2,(x0,(0,1)),(x0,(2,1))),(4,(x0,(2,1)),(x0,(1,0))),(4,(x0,(1,0)),(y0,(2,2))),(2,(x0,(0,1)),(y0,(2,2))),(2,(x0,(2,1)),(y0,(2,2))),]  # (multiplicity of the unordered pair class, e, f)
 ucheck(sum(q[0]for q in pairs)+1==21,"21 unordered pairs with repetition of the 6 touching edges (1 = straight path)")
 zero=[F(0)]*len(A.reps)
 V["E0"],V["OV"],V["TT"]=A.quantum([x0,y0],[(F(1),e0,e0,None)]),zero,zero
 for mu,e,f in pairs:
  sites=list(dict.fromkeys([x0,y0,*e,*f]))
  V["TT"]=combine((1,V["TT"]),(mu*(1 if e==f else 2),A.quantum(sites,[(F(1),e,f,e0)])))
  if e==f:
   V["OV"]=combine((1,V["OV"]),(mu,A.quantum(sites,[(F(1),e0,f,None)])))
 say("quantum terms")
 V["A"]={(0,0):A.Z}  # C(x, y) with 0 <= x <= y <= 2
 for q,(i,j)in{(0,1):((1,1),(1,2)),(1,1):((0,1),(1,0)),(0,2):((0,1),(2,1)),(1,2):((0,0),(1,2)),(2,2):((0,0),(2,2))}.items():
  ucheck(tuple(sorted((abs(i[0]-j[0]),abs(i[1]-j[1]))))==q,"pair class")
  V["A"][q]=A.pair(i,j)
 say("near pairs")
 return dict(A=A,B=B,boxA=boxA,boxB=boxB,V=V)
def functional(V,lam,t):
 """2 E[K] of inequality (3), without the straight path term"""
 c0=(1+2*lam*t)-(2*t+lam*t*t)+t*t
 cf=-(2*t+lam*t*t)+2*t*t
 return combine((2*c0,V["E0"]),(2*cf,V["OV"]),(2*t*t,V["TT"]))
def certify5(o,lam,t,words,eqs,eq_den,alpha,coef,walk):
 """True iff gamma_L <= lam is proved for all even L >= 10^5 with the trial vectors (1 - t H) Phi - sum_p D_p."""
 lam,t=F(lam),F(t)
 ucheck(lam>0 and t>=0,"domain")
 T0=time.time()
 say=lambda*a:print(f"UPPER [{time.time() - T0:6.1f}s]",*a,flush=True)
 A,B,V=o["A"],o["B"],o["V"]
 # 1 + chi >= sum mult mult coef(x, y) C(x, y) - eta
 eta=structure_certificate(alpha,coef,*walk)
 SA,SB=[(F(0),A.Z)],[(F(0),B.Z)]
 for(x,y),v in coef.items():
  m=v*(1 if x==0 else 2)*(1 if y==0 else 2)
  q=(min(x,y),max(x,y))
  ucheck(q in V["A"]or q in V["B"],"structure factor inside the blocks")
  (SA if q in V["A"]else SB).append((-9*lam*m,V["A"][q]if q in V["A"]else V["B"][q]))
 D=Dress(words)
 XA,XB=dress_exact(D,lam,t,A,B)
 say("dressing vectors")
 EA,EB=equality_vectors(A,B,eqs,eq_den)
 say(f"{len(eqs)} translation equalities")
 # Psi != 0: otherwise 6 <= n = <Phi, Phi> / N = t h1 + <Phi, D> / N
 PA=phi_dress(D,A)
 ucheck(box_max_ok(A,*o["boxA"],combine((2*t,V["E0"]),(F(1),PA)),F(5)),"trial vector nonzero")
 X=combine((F(1),functional(V,lam,t)),*SA,(F(1),XA),(F(1),EA))
 Y=combine((2*t*t,V["I4"]),*SB,(F(1),XB),(F(1),EB))
 v4=F(math.ceil(box_max_float(B,*o["boxB"],Y)*10**7)+1,10**7)
 ucheck(box_max_ok(B,*o["boxB"],Y,v4),"2 x 4 block")
 need=6*lam-9*lam*(1+eta)-v4  # (3) with chi replaced by its lower bound
 fl=box_max_float(A,*o["boxA"],X)
 print(f"UPPER 2 x 4 block <= {float(v4):.6f}; 3 x 3 block float max {fl:.6f}, need <= {float(need):.6f}",flush=True)
 o["float_margin"]=float(need)-fl
 return box_max_ok(A,*o["boxA"],X,need)
# ---------- 7. plaquette dressings (README 2b):
PLAQ=((0,0),(1,0),(1,1),(0,1))  # sites of the plaquette p with corner (0, 0), cyclic order
class Field:
 """Matrix arithmetic. p:"""
 def __init__(s,p=None,mag=False):
  s.p,s.mag,s.den=p,mag,1
 def red(s,x):
  """a representative modulo p of size at most p / 2 + 1 (exact:"""
  if s.p is None:
   return x
  q=x*(1.0/s.p)
  np.rint(q,out=q)
  q*=s.p
  return np.subtract(x,q,out=q)
 def num(s,q):  # a rational coefficient
  q=F(q)
  if s.p is None:
   return abs(float(q))if s.mag else float(q)
  r=q.numerator%s.p*pow(q.denominator,-1,s.p)%s.p
  return float(r-s.p if r>s.p//2 else r)
 def arr(s,x):
  x=np.asarray(x)
  if s.p is not None:
   ucheck(x.dtype.kind=="i","integer input")
   return s.red((x%s.p).astype(np.float64))
  return np.abs(x.astype(np.float64))if s.mag else x.astype(np.float64)
 def dot(s,a,b):
  if s.p is not None:
   ucheck(a.shape[1]*(s.p//2+1)**2<B53,"modular product range")
  return s.red(a@b)
 def tdot(s,a,b,ia,ib):
  """tensordot over the axes ia, ib"""
  ra,rb=[i for i in range(a.ndim)if i not in ia],[i for i in range(b.ndim)if i not in ib]
  k=math.prod(a.shape[i]for i in ia)
  r=s.dot(a.transpose(ra+list(ia)).reshape(-1,k),b.transpose(list(ib)+rb).reshape(k,-1))
  return r.reshape([a.shape[i]for i in ra]+[b.shape[i]for i in rb])
 def mul(s,c,a):
  return s.red(s.num(c)*a)
# real Pauli basis of a double leg (bra index, ket index);
WP=np.array([[1,0,0,1],[0,1,1,0],[0,1,-1,0],[1,0,0,-1]],dtype=np.int64)
# bond metric:
BM=np.array([1,-1,1,-1],dtype=np.int64)
ucheck((WP.T@np.diag(BM)@WP==2*np.kron(EPS,EPS)).all(),"bond metric")
def on(op,k,i,v):
 """one-site or two-site integer operator acting on the sites i (tuple) of the vector v of shape (5,)*k + (m,)"""
 return ap1(op,v,i[0])if len(i)==1 else ap2(op,v,*i)
class Dress:
 """All local expectations of D_p. Shapes: vectors (5,)*k + legs."""
 def __init__(s,words):
  """words: list of (Fraction, [operators]);"""
  s.cl=Cluster(PLAQ)
  psi=s.cl.psi
  ucheck([l[0]for l in s.cl.ext]==[p for p in PLAQ for _ in range(2)],"leg order")
  h2=2*np.kron(OPZ,OPZ)+np.kron(OPP,OPM)+np.kron(OPM,OPP)
  den=math.lcm(*[F(c).denominator for c,_ in words])
  d=0
  top=max(sum(o[0]=="P" for o in w)for _,w in words)
  for c,w in words:
   for r in range(4):
    for f in(1,-1):
     pm=[(r+f*i)%4 for i in range(4)]
     v=psi
     for o in reversed(w):
      m={"P":P70,"S":OPZ,"H":h2}[o[0]]
      ucheck(amax(v)<1<<45,"word range")
      v=on(m,4,tuple(pm[i]for i in o[1:]),v)
     co=int(F(c)*den)*70**(top-sum(o[0]=="P" for o in w))*(1 if r%2==0 else-1)
     ucheck(abs(co)*amax(v)<1<<58,"word sum range")
     d=d+co*v
     ucheck(amax(d)<1<<59,"word sum range")
  g=int(np.gcd.reduce(d.reshape(-1)))
  s.psi,s.d,s.scale=psi,d//g,F(g,den*70**top)  # D_p = scale * d
  s.five=None  # integer vectors of dress_terms ("five"), independent of the arithmetic
  # later int64 products multiply s.d by at most 25 * 70 (one P70), 12^3 (metric) and small constants:
  ucheck(amax(s.d)<1<<38,"dressing vector range")
  # the range of Y_p is orthogonal to the ground states of the plaquette:
  ucheck(amax(s.cl.gram(psi,s.d))==0,"dressing orthogonal to the plaquette ground space")
  s.ext=s.cl.ext
 # ---- double tensors ----
 @staticmethod
 def double(K,bra,ket,mets,opened):
  """sum over the closed sites of met * bra * ket; result axes:"""
  k=bra.ndim-(bra.ndim-len(mets))
  n=bra.ndim-k
  closed=[i for i in range(k)if i not in opened]
  m=np.ones((1,))
  for _ in closed:
   m=np.multiply.outer(m,MET.astype(np.float64)).reshape(-1)
  b=bra.transpose(closed+list(opened)+list(range(k,k+n))).reshape(5**len(closed),-1)
  t=ket.transpose(closed+list(opened)+list(range(k,k+n))).reshape(5**len(closed),-1)
  g=K.dot(K.red(b*m[:,None]).T,t)
  o=len(opened)
  g=g.reshape((5,)*o+(2,)*n+(5,)*o+(2,)*n)
  g=g.transpose([x for i in range(o)for x in(i,o+n+i)]+[x for l in range(n)for x in(o+l,2*o+n+l)]).reshape((25,)*o+(4,)*n)
  w=np.abs(WP).astype(np.float64)if K.mag else WP.astype(np.float64)
  for l in range(n):
   g=np.moveaxis(K.red(np.tensordot(w,g,axes=(1,o+l))),0,o+l)
  return g
@lru_cache(None)
def leg_signs(par):
 """sign conventions of Cluster.classical for legs at sites of the given parities; 0 for an odd number of sigma^y"""
 re,im=np.ones((),dtype=np.int8),np.zeros((),dtype=np.int8)  # real part of the product of the factors 1, q, i q, q (q = parity) of the legs
 for q in par:
  a,b=np.array([1,q,0,q],dtype=np.int8),np.array([0,0,q,0],dtype=np.int8)
  re,im=np.multiply.outer(re,a)-np.multiply.outer(im,b),np.multiply.outer(re,b)+np.multiply.outer(im,a)
 return re
def close_legs(K,t,legs):
 """real part and sign conventions of Cluster.classical: legs (site, outer neighbour);"""
 f=leg_signs(tuple(parity(l[0])for l in legs))
 return t*(np.abs(f)if K.mag else f)
class Assembler:
 """classical tensors on growing site sets of a block, all with the same scale:"""
 def __init__(s,K,region):
  s.K,s.reg,s.acc=K,region,{}
 def add(s,sites,legs,t,coef):
  """add coef * t (t closed with close_legs) to the accumulated tensor of the site set"""
  key=frozenset(sites)
  if s.K.mag:  # the magnitude pass also collects the common denominator
   s.K.den=math.lcm(s.K.den,F(coef).denominator)
  t=s.K.mul(coef,t)
  if key not in s.acc:
   s.acc[key]=(t,list(legs))
  else:
   t0,l0=s.acc.pop(key)
   t0+=t.transpose([legs.index(l)for l in l0])
   s.acc[key]=(s.K.red(t0),l0)
 def grow(s,sites,new):
  """integrate a further site into the accumulated tensor of `sites`"""
  t,legs=s.acc.pop(frozenset(sites))
  nb=[(new[0]+d[0],new[1]+d[1])for d in UD]
  a=[i for i,l in enumerate(legs)if l[1]==new]
  b=[nb.index(legs[i][0])for i in a]
  t=s.K.red(np.tensordot(t,ST.astype(np.float64),axes=(a,b)))  # |t| < 2^20, entries of ST sum to at most 15 * 256
  legs=[l for i,l in enumerate(legs)if i not in a]+[(new,q)for i,q in enumerate(nb)if i not in b]
  key=frozenset(sites)|{new}
  if key in s.acc:
   t0,l0=s.acc.pop(key)
   t0+=t.transpose([legs.index(l)for l in l0])
   s.acc[key]=(s.K.red(t0),l0)
  else:
   s.acc[key]=(t,legs)
 def vector(s):
  ucheck(set(s.acc)=={frozenset(s.reg.sites)},"one tensor left")
  t,legs=s.acc.pop(frozenset(s.reg.sites))
  return region_vector(s.reg,t,legs,s.K)
def region_vector(reg,t,legs,K):
 """like Region.vector for float64 arrays (exact integers if K.p is set)"""
 f=np.ascontiguousarray(t.transpose([legs.index(l)for l in reg.legs])).reshape(-1)
 v=np.concatenate([np.concatenate([f[reg.off[k][a:a+2000]].sum(axis=1)for a in range(0,len(L),2000)])if k else f[:1]for k,L in reg.bylen.items()])
 return K.red(np.bincount(reg.orb,weights=v,minlength=len(reg.reps)))
def bond_join(K,L,R,bL,bR,oL=0,oR=0):
 """sum over the opened axis pair (first oL = oR axes) and over the bonds (axes bL of L with bR of R, metric BM / 2)"""
 for a in bR:
  sh=[1]*R.ndim
  sh[a]=4
  R=R*(np.abs(BM)if K.mag else BM).reshape(sh)
 return K.mul(F(1,2**len(bL)),K.tdot(L,R,list(range(oL))+list(bL),list(range(oR))+list(bR)))
def dress_terms(K,D,lam,t,A3,A24,unit,only=None):
 """Adds to A3 (3 x 3 block) and A24 (2 x 4 block) the tensors of the part of <Psi, H Psi> - ... [README 2b]"""
 lam,t=F(lam),F(t)
 sc=D.scale*F(3,2)  # three components, half a plaquette per site
 use=lambda name:only is None or name in only
 ext=D.ext
 psi,d=D.psi.reshape((5,)*4+(2,)*8),D.d.reshape((5,)*4+(2,)*8)
 fpsi,fd=K.arr(psi),K.arr(d)
 kp,kd=[K.arr(MET)]*4,4
 a,s,b=1,2,3  # (1, 0), (1, 1), (0, 1)
 legax=lambda site,nb,o:o+ext.index((site,nb))
 # --- 4 sites
 cl=D.cl
 flat=lambda v:v.reshape((5,)*4+(256,))
 P=lambda i,j,v:ap2(P70,v,i,j)
 chi=lambda i,j:P(i,j,parity(PLAQ[i])*ap1(OPZ,psi,i)+parity(PLAQ[j])*ap1(OPZ,psi,j))
 Phi=sum(parity(PLAQ[i])*ap1(OPZ,psi,i)for i in range(4))
 Psb=P(s,b,d)
 u4=unit(4,4)
 def four(bra,ket,c):
  g=D.double(K,K.arr(bra),K.arr(ket),kp,[])
  A3.add(PLAQ,ext,close_legs(K,g,ext),c/u4)
 if use("four"):
  four(Phi,d,2*lam*sc)
  four(chi(s,b),d,(4*(-2-2*t*lam)+8*t)*sc/70)
  four(chi(s,a),Psb,16*t*sc/70**2)
  four(d,d,-lam*sc*D.scale)
  four(d,Psb,4*sc*D.scale/70)
 # --- 5 sites: p and s' = (2, 1)
 s1=(2,1)
 if use("five")and D.five is None:
  C5=Cluster(list(PLAQ)+[s1])
  lsite=SITE.reshape(5,2,2,2,2)
  ax=legax((1,1),s1,4)
  glue=np.moveaxis(np.tensordot(d,EPS,axes=(ax,0)),-1,ax)  # leg of s -> raw west leg of s1
  d5=np.tensordot(glue,lsite,axes=(ax,3))  # (5)*4, 7 legs, 5, 3 legs (east, north, south) of s1
  d5=np.moveaxis(d5,11,4)
  p5=np.moveaxis(np.tensordot(np.moveaxis(np.tensordot(psi,EPS,axes=(ax,0)),-1,ax),lsite,axes=(ax,3)),11,4)
  e5=[l for l in ext if l!=((1,1),s1)]+[(s1,(3,1)),(s1,(2,2)),(s1,(2,0))]
  ucheck(e5==C5.ext and(p5.reshape(C5.psi.shape)==C5.psi).all(),"5-site cluster")
  chi5=lambda i,j:P(i,j,parity(C5.sites[i])*ap1(OPZ,p5,i)+parity(C5.sites[j])*ap1(OPZ,p5,j))
  Pg,x=P(s,4,d5),chi5(s,4)
  ucheck(amax(d5)<1<<50,"range")
  D.five=C5.sites,e5,d5,Pg,x,P(s,b,d5)+P(s,a,d5),chi5(s,b)+chi5(s,a)
  del Pg,x,d5,p5,glue
 if use("five"):
  sites5,e5,d5,Pg,x,d5_sum,chi5_sum=D.five
  u5,m5=unit(5,5),kp+[K.arr(MET)]
  def five(bra,ket,c):
   g=D.double(K,K.arr(bra),K.arr(ket),m5,[])
   A3.add(sites5,e5,close_legs(K,g,e5),c/u5)
  five(x,d5,(8*(-2-2*t*lam)+16*t)*sc/70)
  five(x,d5_sum,16*t*sc/70**2)
  five(chi5_sum,Pg,16*t*sc/70**2)
  five(d5,Pg,8*sc*D.scale/70)
 # --- <chi_e| P_g D_p>, g = (s, s'), e = (s', t) or (s, u)
 G=K.arr((np.multiply.outer(MET,MET).reshape(-1,1)*P70).reshape(5,5,5,5).transpose(0,2,1,3).reshape(25,25))  # (bra k, ket k), (bra j, ket j)
 def three(asm,sidx,site1,sitet,c,second=None):
  L=D.double(K,fpsi,fd,[K.arr(MET)]*4,[sidx])
  c2=Cluster([site1,sitet])
  n=len(c2.ext)
  x2=ap2(P70,parity(site1)*ap1(OPZ,c2.psi,0)+parity(sitet)*ap1(OPZ,c2.psi,1),0,1)
  R=D.double(K,K.arr(x2.reshape((5,5)+(2,)*n)),K.arr(c2.psi.reshape((5,5)+(2,)*n)),[K.arr(MET)]*2,[0])
  R=K.dot(G,R.reshape(25,-1)).reshape(R.shape)
  bonds=[((PLAQ[sidx],site1),(site1,PLAQ[sidx]))]+([second]if second else[])
  T=bond_join(K,L,R,[1+ext.index(x)for x,_ in bonds],[1+c2.ext.index(y)for _,y in bonds],1,1)
  legs=[l for l in ext if l not in[x for x,_ in bonds]]+[l for l in c2.ext if l not in[y for _,y in bonds]]
  asm.add(list(PLAQ)+[site1,sitet],legs,close_legs(K,T,legs),c/unit(6,5+len(bonds)))
 c6=16*t*sc/70**2
 if use("e22"):
  three(A3,s,s1,(2,2),c6)
 if use("e20"):
  three(A3,s,s1,(2,0),c6,(((1,0),(2,0)),((2,0),(1,0))))
 if use("e24"):
  three(A24,b,(0,2),(0,3),c6)
 if use("e12"):
  L=D.double(K,fpsi,fd,[K.arr(MET)]*4,[s])  # (k0 raw bra, k ket)
  site=SITE.reshape((5,)+(2,)*4)
  rs=D.double(K,K.arr(site),K.arr(site),[K.arr(MET)],[0]).reshape(25,-1)  # (bra, ket) x 4 legs E, N, W, S
  R1=K.dot(G,rs).reshape(5,5,4**4)  # (kbar, k; legs of s')
  Ae=np.kron(OPZ,np.eye(5,dtype=np.int64))*parity((1,1))+np.kron(np.eye(5,dtype=np.int64),OPZ)*parity((1,2))
  E2=(P70@Ae).reshape(5,5,5,5)*MET.reshape(1,5,1,1)  # (kbar ibar; k0 i0)
  R2=K.dot(K.arr(E2.transpose(2,0,3,1).reshape(25,25)),rs).reshape(5,5,4**4)  # (k0, kbar; legs of u)
  R=K.dot(R2.transpose(0,2,1).reshape(-1,5),R1.reshape(5,-1)).reshape((5,4**4,5,4**4)).transpose(0,2,1,3).reshape((25,)+(4,)*8)
  u=(1,2)
  lu,l1=[(u,(u[0]+x,u[1]+y))for x,y in UD],[(s1,(s1[0]+x,s1[1]+y))for x,y in UD]
  bl=[1+ext.index(((1,1),u)),1+ext.index(((1,1),s1))]
  br=[1+3,1+4+2]
  T=bond_join(K,L,R,bl,br,1,1)
  legs=[l for i,l in enumerate(ext)if i+1 not in bl]+[l for i,l in enumerate(lu+l1)if i+1 not in br]
  A3.add(list(PLAQ)+[u,s1],legs,close_legs(K,T,legs),c6/unit(6,6))
  del L,R,T
 # --- <D_p| (4 P_(s b) - lam) |D_p'>, p' = p + (1, 1), common site c = s
 if use("corner"):
  rest=[(0,0),(1,0),(0,1)]
  cu=Cluster(rest)
  U=cu.psi.reshape((5,)*3+(2,)*8)
  w=np.abs(WP).astype(np.float64)if K.mag else WP.astype(np.float64)
  m3=np.multiply.outer(np.multiply.outer(MET,MET),MET).reshape(-1,1)
  def side(v,vleg_open,U,uleg_open,dress_is_bra):
   """v: (rest, c; legs), U: (rest; legs); returns (kc, bra-open 4, ket-open 4) x 6 double legs"""
   vl=[i for i in range(8)if i not in vleg_open]
   ul=[i for i in range(8)if i not in uleg_open]
   v=K.arr((v.transpose([0,1,2,3]+[4+i for i in vleg_open]+[4+i for i in vl]).reshape(125,-1)*m3))
   U=K.arr(U.transpose([0,1,2]+[3+i for i in uleg_open]+[3+i for i in ul]).reshape(125,-1))
   g=K.dot(v.T,U).reshape((5,4)+(2,)*6+(4,)+(2,)*6)  # kc, v-open, v legs, u-open, u legs
   if dress_is_bra:
    g=g.transpose([0,1,8]+[x for l in range(6)for x in(2+l,9+l)])
   else:
    g=g.transpose([0,8,1]+[x for l in range(6)for x in(9+l,2+l)])
   g=g.reshape((80,)+(4,)*6)
   for l in range(6):
    g=np.moveaxis(K.red(np.tensordot(w,g,axes=(1,1+l))),0,1+l)
   return g.reshape(80,-1)
  order=[0,1,3,2]  # positions of rest, then c, for p
  dv=lambda v:v.transpose(order+list(range(4,12)))
  E,N,W,S_=[((1,1),(1+x,1+y))for x,y in UD]
  uw,us=cu.ext.index(((0,1),(1,1))),cu.ext.index(((1,0),(1,1)))
  Ut=np.moveaxis(np.tensordot(U,EPS,axes=(3+uw,0)),-1,3+uw)
  Ut=np.moveaxis(np.tensordot(Ut,EPS,axes=(3+us,0)),-1,3+us)
  legsL=[l for l in ext if l not in(E,N)]
  ucheck([l for l in cu.ext if l not in(((0,1),(1,1)),((1,0),(1,1)))]==[l for l in ext if l[0]in((0,0),(1,0))]+[l for l in ext if l[0]==(0,1)]and legsL==[l for l in ext if l[0]!=(1,1)],"corner legs")
  # p' = p + (1, 1): its corner c is position 0; rest' = (2, 1), (2, 2), (1, 2)
  sh=lambda q:(q[0]+1,q[1]+1)
  ext2=[(sh(x),sh(y))for x,y in ext]
  rest2=[(2,1),(2,2),(1,2)]
  cu2=Cluster(rest2)
  ue,un=cu2.ext.index(((2,1),(1,1))),cu2.ext.index(((1,2),(1,1)))
  U2=cu2.psi.reshape((5,)*3+(2,)*8)
  U2=np.moveaxis(np.tensordot(U2,EPS,axes=(3+ue,1)),-1,3+ue)
  U2=np.moveaxis(np.tensordot(U2,EPS,axes=(3+un,1)),-1,3+un)
  legsR=[l for l in ext2 if l[0]!=(1,1)]
  ucheck([l for l in cu2.ext if l[1]!=(1,1)]==legsR,"corner legs 2")
  d2=d.transpose([1,2,3,0]+list(range(4,12)))
  R=side(d2,[ext2.index(W),ext2.index(S_)],U2,[ue,un],False)
  mc=np.kron(MET,np.ones(16,dtype=np.int64)).reshape(-1,1)
  R=K.red(R*mc)
  legs=[l for l in legsL]+legsR
  # bra legs of c in p: E, N in the order (E, N) as U2 open (ue, un); ket legs of c in p':
  for v,c in((d,-4*lam*sc*D.scale),(Psb,16*sc*D.scale/70)):
   Lm=side(dv(v),[ext.index(E),ext.index(N)],Ut,[uw,us],True)
   T=K.dot(Lm.T,R).reshape((4,)*12)
   A3.add(rest+[(1,1)]+rest2,legs,close_legs(K,T,legs),c/unit(7,8))
  del T,Lm,R
 # --- <D_p| P_g |D_p'>, p' = p + (0, 2), g = (0, 1) - (0, 2); 2 x 4 block
 if use("inline"):
  L=D.double(K,fd,fpsi,[K.arr(MET)]*4,[b])
  R=D.double(K,fpsi,fd,[K.arr(MET)]*4,[0])
  R=K.dot(G,R.reshape(25,-1)).reshape(R.shape)
  up=lambda q:(q[0],q[1]+2)
  ext2=[(up(x),up(y))for x,y in ext]
  bl=[((0,1),(0,2)),((1,1),(1,2))]
  T=bond_join(K,L,R,[1+ext.index(x)for x in bl],[1+ext2.index((y,x))for x,y in bl],1,1)
  legs=[l for l in ext if l not in bl]+[l for l in ext2 if(l[1],l[0])not in bl]
  A24.add(list(PLAQ)+[up(q)for q in PLAQ],legs,close_legs(K,T,legs),8*sc*D.scale/70/unit(8,10))
def dress_vectors(K,D,lam,t,A,B,unit):
 """the two coefficient vectors (orbit sums over matchings) of the part with D, 3 x 3 block A and 2 x 4 block B"""
 A3,A24,p=Assembler(K,A),Assembler(K,B),list(PLAQ)
 part=lambda*names:dress_terms(K,D,lam,t,A3,A24,unit,names)  # few large tensors are alive at any time
 part("e24")
 A24.grow(p+[(0,2),(0,3)],(1,2))
 A24.grow(p+[(0,2),(0,3),(1,2)],(1,3))
 part("inline")
 v24=A24.vector()
 part("four","five","e22")
 A3.grow(p,(2,1))
 A3.grow(p+[(2,1)],(2,2))
 A3.grow(p+[(2,1),(2,2)],(1,2))
 part("e12")
 A3.grow(p+[(2,1),(1,2)],(2,2))
 part("corner")
 A3.grow(p+[(2,1),(2,2),(1,2)],(2,0))
 part("e20")
 A3.grow(p+[(2,1),(2,0)],(2,2))
 A3.grow(p+[(2,1),(2,0),(2,2)],(1,2))
 A3.grow([q for q in A.sites if q!=(0,2)],(0,2))
 return A3.vector(),v24
def scale_units():
 """scale(k sites, b inner bonds) = x^k y^b, from one and two sites; verified on the plaquette"""
 x=cluster_scale(Cluster([(0,0)]))
 y=cluster_scale(Cluster([(0,0),(1,0)]))/x**2
 ucheck(cluster_scale(Cluster(PLAQ))==x**4*y**4,"scale of the plaquette")
 return lambda k,b:x**k*y**b
ROUNDS=[]
def dress_exact(D,lam,t,A,B):
 """dress_vectors as exact rational vectors:"""
 unit=scale_units()
 K=Field(None,True)  # nonnegative floats: every sum of products has relative error far below 1e-6
 K.den=1
 bound=[float(v.max())for v in dress_vectors(K,D,lam,t,A,B,unit)]
 den=K.den*4  # coefficients given to Assembler.add, times at most two bond factors 1/2
 need=2*den*math.ceil(max(bound)*1.001+1)
 p,M,acc=1<<21,1,None
 while M<=need:
  p-=1
  while any(p%q==0 for q in range(2,1500)if q<p):
   p-=1
  if den%p==0:
   continue
  res=np.concatenate(dress_vectors(Field(p),D,lam,t,A,B,unit))
  ucheck((res==np.rint(res)).all()and np.abs(res).max()<p,"residues")
  res=[int(x)*den%p for x in res.astype(np.int64)]
  if acc is None:
   acc,M=res,p
  else:
   inv=pow(M,-1,p)
   acc=[a+M*((r-a)*inv%p)for a,r in zip(acc,res)]
   M*=p
  ROUNDS.append(p)
 out=[F(a-M if a>M//2 else a,den)for a in acc]
 ucheck(max(abs(x)for x in out)<=F(max(bound)*1.001+1),"size bound")
 n=len(A.reps)
 return out[:n],out[n:]
def observable(cut,M,S):
 """integer tensor on the legs of a block in the form of Cut:"""
 tens={}
 for v in cut.reg.sites:
  nb=[(v[0]+d[0],v[1]+d[1])for d in UD]
  ten=(SX if v in M else ST).copy()
  for k in range(4):
   if frozenset((v,nb[k]))in S:  # without the factor of the edge only the constant term remains
    np.moveaxis(ten,k,0)[1:]=0
  tens[v]=ten
 return cut.product(tens,sum(v in M for v in cut.half[0])%2)
def congruent(o1,o2):
 """is there a lattice symmetry (translation times point symmetry) mapping observable o1 = (M, S) to o2?"""
 n1=(frozenset(o1[0]),frozenset(frozenset(e)for e in o1[1]))
 n2=(frozenset(o2[0]),frozenset(frozenset(e)for e in o2[1]))
 pts=lambda n:sorted(n[0]|{p for e in n[1]for p in e})
 for m in LATTICE:
  g=lambda p:(m[0]*p[0]+m[1]*p[1],m[2]*p[0]+m[3]*p[1])
  a,b=min(g(p)for p in pts(n1)),min(pts(n2))
  h=lambda p:(g(p)[0]-a[0]+b[0],g(p)[1]-a[1]+b[1])
  if(frozenset(map(h,n1[0])),frozenset(frozenset(map(h,e))for e in n1[1]))==n2:
   return True
 return False
def equality_vectors(A,B,eqs,den):
 """eqs: list of (m, kind, o1, o2), m an integer: [README 2c]""" ""
 use={"A":{},"B":{}}
 for m,kind,o1,o2 in eqs:
  ucheck(kind in "AB" and congruent(o1,o2)and len(o1[0])%2==0,"equality")
  use["A"][o1]=use["A"].get(o1,0)+m
  use[kind][o2]=use[kind].get(o2,0)-m
 out=[]
 for reg,u in((A,use["A"]),(B,use["B"])):
  cut=Cut(reg)
  tot,size=np.zeros(cut.table(0)[1],dtype=np.int64),0
  for(M,S),m in u.items():
   if m:
    ucheck(set(M)<=set(reg.sites)and all(set(e)<=set(reg.sites)for e in S),"inside the block")
    x=np.rint(observable(cut,set(M),{frozenset(e)for e in S})).astype(np.int64)
    size+=abs(m)*amax(x)
    ucheck(size<I63,"equality range")
    tot+=m*x
  g=max(int(np.gcd.reduce(tot.reshape(-1))),1)
  tot//=g
  lo=((tot+(1<<23))%(1<<24))-(1<<23)
  tot-=lo
  tot>>=24
  hi=tot
  ucheck(amax(hi)<1<<45,"limb")
  v=[a+(b<<24)for a,b in zip(reg.orbit_sums(lo,cut),reg.orbit_sums(hi,cut))]
  out.append([F(g*a,den)for a in v])
 return out
def phi_dress(D,A):
 """numerator vector of <Phi, D> / N (sum of the three components)"""
 psi=D.psi.reshape((5,)*4+(256,))
 Phi=sum(parity(PLAQ[i])*ap1(OPZ,psi,i)for i in range(4))
 g=D.cl.gram(Phi,D.d)
 ucheck(amax(g)<I63//(1<<10),"range")
 t=D.cl.classical(g+g.T)
 gc=max(int(np.gcd.reduce(t.reshape(-1))),1)
 t=t//gc
 v,scale,base=[0]*len(A.reps),1,1<<20
 while t.any():  # signed limbs keep every contraction inside int64
  lo=((t+base//2)%base)-base//2
  w=A.vector(*grow(lo,list(D.cl.ext),grow_order(D.cl.sites,[r for r in A.sites if r not in D.cl.ix])))
  v=[a+scale*b for a,b in zip(v,w)]
  t,scale=(t-lo)//base,scale*base
 c=D.scale*F(3,2)*gc/2/cluster_scale(D.cl)
 return[c*x for x in v]
# Trial vector, multipliers and coefficients: [README 2b]
LAM,T_DRESS=F(159227,10000000),F(33,40)
# (coefficient, operators applied right to left):
WORDS=[(F(51,1000),[('P',0,1),('P',0,3),('H',0,1),('S',0)]),(F(-61,500),[('P',0,1),('P',0,3),('S',0)]),(F(9,1000),[('P',0,1),('P',0,3),('H',1,3),('S',0)]),(F(-749,1000),[('P',0,1),('P',1,2),('P',2,3),('S',2)]),(F(-19,500),[('P',0,1),('P',1,2),('H',0,2),('S',2)]),]
# (multiplier * EQ_DEN, block of the second place, observable at the first place, the same observable at the second place);
EQ_DEN=1000
EQS=[(-96189,'A',(((0,1),(2,1)),(((1,0),(1,1)),((1,1),(2,1)))),(((0,2),(2,2)),(((1,1),(1,2)),((1,2),(2,2))))),(4576,'B',(((1,2),(2,2)),(((0,2),(1,2)),((1,1),(1,2)))),(((1,1),(1,2)),(((0,2),(1,2)),((1,2),(1,3))))),(-32930,'A',(((0,1),(1,0),(1,1),(2,1)),(((1,0),(1,1)),((1,1),(2,1)))),(((0,2),(1,1),(1,2),(2,2)),(((1,1),(1,2)),((1,2),(2,2))))),(168221,'A',(((0,0),(2,1)),(((0,1),(1,1)),)),(((0,1),(2,2)),(((0,2),(1,2)),))),(-224620,'A',(((0,0),(2,1)),(((0,0),(0,1)),((1,1),(2,1)))),(((0,1),(2,2)),(((0,1),(0,2)),((1,2),(2,2))))),(127327,'A',(((0,0),(2,1)),(((0,1),(1,1)),((1,1),(2,1)))),(((0,1),(2,2)),(((0,2),(1,2)),((1,2),(2,2))))),(-1152796,'A',(((0,1),(1,1),(2,0),(2,1)),(((1,0),(1,1)),)),(((0,2),(1,2),(2,1),(2,2)),(((1,1),(1,2)),))),(-203267,'A',(((0,0),(2,1)),(((0,1),(1,1)),((1,0),(1,1)))),(((0,1),(2,2)),(((0,2),(1,2)),((1,1),(1,2))))),(108650,'A',(((0,1),(1,1),(2,0),(2,1)),(((1,0),(2,0)),)),(((0,2),(1,2),(2,1),(2,2)),(((1,1),(2,1)),))),(570827,'A',(((0,1),(1,1),(2,0),(2,1)),(((0,0),(1,0)),((1,0),(1,1)))),(((0,2),(1,2),(2,1),(2,2)),(((0,1),(1,1)),((1,1),(1,2))))),(61988,'B',(((0,2),(1,2),(2,1),(2,2)),(((0,2),(1,2)),((2,1),(2,2)))),(((0,1),(1,1),(1,2),(1,3)),(((0,1),(1,1)),((1,2),(1,3))))),(2809,'B',(((1,2),(2,2)),(((1,0),(2,0)),((1,2),(2,2)))),(((0,2),(1,2)),(((0,0),(1,0)),((0,2),(1,2))))),(190199,'A',(((0,0),(1,1),(2,0),(2,1)),(((0,0),(1,0)),((1,1),(2,1)))),(((0,1),(1,2),(2,1),(2,2)),(((0,1),(1,1)),((1,2),(2,2))))),(-369378,'A',(((0,0),(1,1),(2,0),(2,1)),(((1,0),(2,0)),((1,1),(2,1)))),(((0,1),(1,2),(2,1),(2,2)),(((1,1),(2,1)),((1,2),(2,2))))),(129697,'A',(((0,1),(1,1),(2,0),(2,1)),(((1,0),(2,0)),((2,0),(2,1)))),(((0,2),(1,2),(2,1),(2,2)),(((1,1),(2,1)),((2,1),(2,2))))),(17618,'B',(((0,1),(1,1),(1,2),(2,2)),(((1,2),(2,2)),((2,1),(2,2)))),(((0,1),(0,2),(1,0),(1,1)),(((0,0),(1,0)),((1,0),(1,1))))),(83950,'A',(((0,2),(1,2)),(((0,2),(1,2)),((1,1),(1,2)))),(((1,2),(2,2)),(((1,2),(2,2)),((2,1),(2,2))))),(-69032,'A',(((0,2),(1,2)),(((0,0),(0,1)),((1,1),(1,2)))),(((1,2),(2,2)),(((1,0),(1,1)),((2,1),(2,2))))),(-7915,'B',(((0,1),(2,2)),(((0,1),(1,1)),((1,2),(2,2)))),(((0,3),(1,1)),(((0,2),(0,3)),((1,1),(1,2))))),(-17777,'B',(((0,1),(1,2),(2,1),(2,2)),(((1,2),(2,2)),((2,1),(2,2)))),(((0,0),(0,2),(1,0),(1,1)),(((0,0),(1,0)),((1,0),(1,1))))),(7017,'B',(((0,1),(2,2)),(((1,1),(2,1)),((1,2),(2,2)))),(((0,3),(1,1)),(((0,1),(0,2)),((1,1),(1,2))))),(-6774,'B',(((1,2),(2,2)),(((1,2),(2,2)),((2,1),(2,2)))),(((1,0),(1,1)),(((0,0),(1,0)),((1,0),(1,1))))),(3088,'B',(((1,2),(2,2)),(((1,2),(2,2)),((2,1),(2,2)))),(((0,3),(1,3)),(((0,3),(1,3)),((1,2),(1,3))))),(-3054,'B',(((1,2),(2,2)),(((1,1),(2,1)),((1,2),(2,2)))),(((0,3),(1,3)),(((0,2),(1,2)),((0,3),(1,3))))),(-304087,'A',(((0,0),(0,2),(1,0),(1,2)),(((1,0),(1,1)),((1,1),(1,2)))),(((1,0),(1,2),(2,0),(2,2)),(((2,0),(2,1)),((2,1),(2,2))))),(14338,'B',(((0,2),(2,2)),(((0,1),(0,2)),((1,2),(2,2)))),(((1,0),(1,2)),(((0,2),(1,2)),((1,0),(1,1))))),(219846,'A',(((0,1),(1,1),(2,0),(2,1)),(((0,0),(0,1)),((2,0),(2,1)))),(((0,2),(1,2),(2,1),(2,2)),(((0,1),(0,2)),((2,1),(2,2))))),(-44555,'B',(((0,1),(1,2),(2,1),(2,2)),(((0,1),(1,1)),((2,1),(2,2)))),(((0,1),(0,3),(1,1),(1,2)),(((0,1),(1,1)),((0,2),(0,3))))),(16202,'B',(((0,1),(1,2),(2,1),(2,2)),(((1,1),(2,1)),((2,1),(2,2)))),(((0,1),(0,3),(1,1),(1,2)),(((0,1),(0,2)),((0,1),(1,1))))),(-6422,'B',(((1,2),(2,2)),(((1,2),(2,2)),((2,1),(2,2)))),(((1,1),(1,2)),(((0,1),(1,1)),((1,1),(1,2))))),(-7303,'B',(((0,2),(2,2)),(((0,2),(1,2)),((1,2),(2,2)))),(((1,1),(1,3)),(((1,1),(1,2)),((1,2),(1,3))))),(79306,'A',(((1,0),(2,1)),(((0,0),(0,1)),((1,0),(1,1)))),(((1,1),(2,2)),(((0,1),(0,2)),((1,1),(1,2))))),(-2618,'B',(((1,1),(2,2)),(((1,1),(2,1)),((1,2),(2,2)))),(((0,1),(1,2)),(((0,1),(1,1)),((0,2),(1,2))))),(5027,'B',(((0,1),(1,1),(1,2),(2,2)),(((1,1),(2,1)),((1,2),(2,2)))),(((0,1),(0,2),(1,0),(1,1)),(((0,0),(0,1)),((1,0),(1,1))))),(-2873,'B',(((0,2),(1,1),(1,2),(2,2)),(((1,1),(2,1)),((1,2),(2,2)))),(((0,1),(1,0),(1,1),(1,2)),(((0,0),(0,1)),((1,0),(1,1))))),(1688,'B',(((1,2),(2,2)),(((0,1),(1,1)),((1,2),(2,2)))),(((1,0),(1,1)),(((0,1),(0,2)),((1,0),(1,1))))),(-2595,'B',(((0,2),(2,2)),(((1,2),(2,2)),((2,1),(2,2)))),(((1,0),(1,2)),(((0,0),(1,0)),((1,0),(1,1))))),(14732,'B',(((0,1),(1,2),(2,1),(2,2)),(((0,1),(1,1)),((2,1),(2,2)))),(((0,0),(0,2),(1,0),(1,1)),(((0,0),(1,0)),((0,1),(0,2))))),(4730,'B',(((1,0),(1,2),(2,0),(2,2)),(((1,2),(2,2)),((2,1),(2,2)))),(((0,1),(0,3),(1,1),(1,3)),(((0,3),(1,3)),((1,2),(1,3))))),(17809,'B',(((0,2),(1,2),(2,1),(2,2)),(((1,2),(2,2)),((2,1),(2,2)))),(((0,0),(1,0),(1,1),(1,2)),(((0,0),(1,0)),((1,0),(1,1))))),(-19993,'B',(((0,2),(1,2),(2,1),(2,2)),(((0,2),(1,2)),((2,1),(2,2)))),(((0,0),(1,0),(1,1),(1,2)),(((0,0),(1,0)),((1,1),(1,2))))),(-1916,'B',(((1,2),(2,2)),(((1,2),(2,2)),((2,0),(2,1)))),(((0,3),(1,3)),(((0,3),(1,3)),((1,1),(1,2))))),(13486,'A',(((0,2),(1,2)),(((0,2),(1,2)),((1,0),(1,1)))),(((1,2),(2,2)),(((1,2),(2,2)),((2,0),(2,1))))),(-6397,'B',(((0,1),(1,1),(1,2),(2,2)),(((1,1),(1,2)),((1,2),(2,2)))),(((0,1),(0,2),(1,0),(1,1)),(((0,1),(1,1)),((1,0),(1,1))))),(1515,'B',(((1,2),(2,2)),(((0,2),(1,2)),((1,2),(2,2)))),(((1,0),(1,1)),(((1,0),(1,1)),((1,1),(1,2))))),(-66946,'A',(((0,0),(1,0),(1,1),(2,1)),(((0,1),(1,1)),((2,0),(2,1)))),(((0,1),(1,1),(1,2),(2,2)),(((0,2),(1,2)),((2,1),(2,2))))),(402,'B',(((1,1),(2,2)),(((1,2),(2,2)),((2,1),(2,2)))),(((0,2),(1,3)),(((0,3),(1,3)),((1,2),(1,3))))),(-764,'B',(((1,1),(2,2)),(((1,1),(2,1)),((1,2),(2,2)))),(((0,2),(1,3)),(((0,2),(1,2)),((0,3),(1,3))))),(-1083,'B',(((1,1),(2,2)),(((1,1),(2,1)),((1,2),(2,2)))),(((0,3),(1,2)),(((0,2),(0,3)),((1,2),(1,3))))),(1333,'B',(((1,2),(2,2)),(((1,2),(2,2)),((2,1),(2,2)))),(((0,1),(1,1)),(((0,1),(1,1)),((1,0),(1,1))))),]
# structure factor: alpha_x and a(x, y) of README 2d in units of 10^-6;
ALPHA=[F(q,10**6)for q in(-6383176,9913467,-910764,-2070182,85305,48994,18199,4832,631,)]
COEF={k:F(q,10**6)for k,q in{(0,0):-10451229,(0,1):12814341,(0,2):-63651472,(0,3):1413780,(1,0):11935861,(1,1):-6104121,(1,2):60699170,(1,3):3256190,(2,0):-859670,(2,1):-569998,(2,2):-9131843,(3,0):-1953706,(3,1):-3257061}.items()}
WALK=(F(733,1000),F(37,50),F(1,1000))
def main():
 data=upper_data()
 check(certify5(data,LAM,T_DRESS,WORDS,EQS,EQ_DEN,ALPHA,COEF,WALK),"upper end")
 del data
 matchings.cache_clear()
 automaton.cache_clear()
 leg_signs.cache_clear()
 gc.collect()
 print(f"UPPER END CERTIFIED: gamma_L <= {LAM} = {float(LAM)} for all even L >= 10^5",flush=True)
 star()
 ring_check()
 lo,lo_str=certify_lower_bound()
 check(0<lo<=LAM and F(lo_str)==lo,"interval")
 print(json.dumps({"interval":[lo_str,str(LAM)]}))
if __name__=="__main__":
 main()

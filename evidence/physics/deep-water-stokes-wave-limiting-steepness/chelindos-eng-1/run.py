#!/usr/bin/env python3
"""Certified ~204-digit enclosure of the limiting deep-water Stokes wave steepness s_ext = H / lambda.

Combines (Apache-2.0):
  1. Primal exact dyadic profile, crest cap, Two-Ellipse Bootstrap panels, and libm-free float64
     contraction proof adapted from raidwaleed PR #295118 (commit a49f55d2).
  2. Exact analytic trough-factorized height adjoint F_H(z) = G_12(1+z)*log(1+z) + R_smooth(z)
     adapted from SamPetkov PR #329861 (commit 2e8b1b5d), giving quadratic O(r_* * eps_adj) error.
  3. Banded Taylor/Laurent poles, O(1) integer interval-to-ball conversion, exact factored
     quadratic ellipse denominator bounds, and exact Chebyshev inner-product quadrature.
Global uniqueness of the limiting Stokes wave is invoked from Kobayashi (2010).
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS","1")
os.environ.setdefault("OMP_NUM_THREADS","1")
os.environ.setdefault("MKL_NUM_THREADS","1")
import math,json,zlib,base64,struct,sys,time
from fractions import Fraction
import numpy as np
import mpmath as mp
A_MAX=13.0;R_MU=7;K_GRANT=404;P_POLES=1000;M_SIN=460;B_CERT=505
B_WORK=800;DPS_WORK=252;B_ADJ=384;X_MAX=43.0;D_OUT=210;SIG_POW=34
M0=12;Q_CA=288;Q_TA=448;D_A=360
P_C=230;S_C=151444;TMAX_C=(1, 1)
P_T=165;S_T=107185;TMAX_T=(1, 1)
ALPHAS_OSC=((0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 0), (0, 2, 0, 0), (1, 1, 0, 0), (2, 0, 0, 0), (0, 3, 0, 0), (1, 2, 0, 0), (2, 1, 0, 0), (0, 0, 1, 0), (3, 0, 0, 0), (0, 4, 0, 0), (1, 3, 0, 0), (2, 2, 0, 0), (0, 1, 1, 0), (3, 1, 0, 0), (1, 0, 1, 0), (4, 0, 0, 0), (0, 5, 0, 0), (1, 4, 0, 0), (2, 3, 0, 0), (0, 2, 1, 0), (3, 2, 0, 0), (1, 1, 1, 0), (4, 1, 0, 0), (0, 6, 0, 0), (2, 0, 1, 0), (0, 0, 0, 1), (5, 0, 0, 0), (1, 5, 0, 0), (2, 4, 0, 0), (0, 3, 1, 0), (3, 3, 0, 0), (1, 2, 1, 0), (4, 2, 0, 0), (0, 7, 0, 0), (2, 1, 1, 0), (0, 1, 0, 1), (5, 1, 0, 0), (0, 0, 2, 0), (1, 6, 0, 0), (3, 0, 1, 0), (1, 0, 0, 1), (6, 0, 0, 0), (2, 5, 0, 0), (0, 4, 1, 0), (3, 4, 0, 0), (1, 3, 1, 0), (4, 3, 0, 0), (0, 8, 0, 0))
ALPHAS_REAL=((1, 1, 0, 0), (0, 3, 0, 0), (1, 2, 0, 0), (2, 1, 0, 0), (0, 0, 1, 0), (0, 4, 0, 0), (1, 3, 0, 0), (2, 2, 0, 0), (0, 1, 1, 0), (3, 1, 0, 0), (1, 0, 1, 0), (0, 5, 0, 0), (1, 4, 0, 0), (2, 3, 0, 0), (0, 2, 1, 0), (3, 2, 0, 0), (1, 1, 1, 0), (4, 1, 0, 0), (0, 6, 0, 0), (2, 0, 1, 0), (0, 0, 0, 1), (1, 5, 0, 0), (2, 4, 0, 0), (0, 3, 1, 0), (3, 3, 0, 0), (1, 2, 1, 0), (4, 2, 0, 0), (0, 7, 0, 0), (2, 1, 1, 0), (0, 1, 0, 1), (5, 1, 0, 0), (0, 0, 2, 0), (1, 6, 0, 0), (3, 0, 1, 0), (1, 0, 0, 1), (2, 5, 0, 0), (0, 4, 1, 0), (3, 4, 0, 0), (1, 3, 1, 0), (4, 3, 0, 0), (0, 8, 0, 0))
CERT_B85 = ("""
c-jB~K>okKa_yd0kXR3SSie2y)V`T_nMN^>W>;a>Jbmv5TM3C^39VN2;GCQE-xn^t`ur!lv8s1$5k6dv7WpPuVU&bF1!y5~>|`oimxY#tFDn9XAMz$EjiiP0
<2gpdGrB$i+3791WDB)KdO|qI7`ZMQ_@%CPK%yYBQeo!PYb>I_E+7vI0><^O2RFU<Lw`FQpjv94-(QTE3dtZgF5}Dew2E`>G2>Z`o6L_!P?*=P@CDjqpUO8E
VFo~b%!Uv?q_q%nA>ehbUOM3w-hr2W?TMQ*bx_z6)kxW=+tl@ear^huIJH>x`HG4PAKozOpzdm>DE%|^4{butB;P*-R|7x5SEUQTc}uVj>^fE!lyVLYm4RMm
P79~a1-Lm7qjMfH`wLOX3-g%mPzW6NQC8rL@MYJ__=h%CVK=`Vd5eAwyEj9pGvQFY*YuS_N1*8$FVP-uHnS%BHNqpy5>*3qaXL*kjctZQyLljiRiwiaM01gK
7_?>`{U|<%qcG;WzzN{*qTV<P{`Xn2@f|SZeonh}(0oK*6Z+GY22s2CCZ)_{KPxKm?q6IS?b4_4JGX>+lc<f#O};i5x&eRE-3I&ULfc7dC-v??^0hF(>iAsL
CX)U&b&(BT$NT+)Wya9NoA0qF7|C!NVlSmmhjoEdX%<_@KE_Xlr0SMvr?L4;M{&2N9zzp<5|0|Ere-T%y)OfAibcnmkg*`bi8jYpP<F_!g=H^C!Bb0V+Vhvv
4p=}x1B}qM$`A)M)Li<ec<KYZkj0vUWA-2al|)+0gtvu<XKepqgk9Sqg8XM~GmGwnvvEZJ{L8l%;?HN)OXlvr25I<}=vXdU?Co_~Yss2!(x2KJ7|?W-X=!P#
3As)(JJ}_XRL9Ohf4LALw-?URRX0qEo6NMfp&AHv<XXQJdz<caQ<Y1GmTl)GtLT+j{8(}xPnQ>(Xjxn-#~0grErO`ja_51ZNu%UXet0&AG4Q#^q%F7Q>{`*q
q)k4>9}Y1pf&E5NP^HL6%9FztDo+cz<eK*6v#!Ta|H!Oc3M@T9Gj3#P2<yl=XEsO1M^JRyWJNE0c<xcIA-)04Ie?<~u2<}3GY}*k{Bfos3D_JfH2VDv)N6~X
NKlJKMhv_oIvay_ML5n{9KZWBTUVcQ1r9{dXpqe%zE;>Og0jVHz$Wszs`HS1`h_?6iVDSih*;BDONOOnV9V#*m&}ksdTpw`NgBpFwbin1P+%4-d^DEnQ=K_J
$^)mRW#ou%Wdp9z4D|6$OYCRIYk>im+1K9h9a?&R6qSMgRkle;KDPo}F~vV>ThtJ&+X3MKarkHX0Z6_9XJSq60VB)*R5nhEL{PUiwc=QS*nB-^p}K(6sPvh%
TD*#F1Nhw|<c<QguM<f3;#?$eu|Se3jL1l^JwF2gqE7j~uPj4Lh9)JyRY0RNk=_}@0{KW;v+paOZGbTsoE78%P%p3#$)aN~e`T2E8Fu*VDPjN49r;{<YrYHR
LB=9_g#OBX&uT@Fn?Q?ibR+D2#{$tmHX|htN1LX=jrzZlcLUfEp8~QV)_TFCWm#LyAPBFumT(rtzYp?c$O1>oaGvLq;GMX;lIW5smJ)+izNo_|(g~i6+q%40
aM}6=6tKcgYsC#@Nq~)q`9j!7p*W#qJE3fyz5)G4mq}~?ucjdtwJQa$LBY6ZUyQ(jM}E{yD(TZc%7TT&L3?}x+;hHeY6qg1M{NckO9xpEwDs562mho#;a?*$
H~b@%Mso9wG$|k-Bem<P&P4WiY7c!zzY)!Sj({}MeIm|3Hs}0Q%E;rUNXwse?N|X+ZQ?hkr+YnedvOG464uIo8Co_@@o?-Zo}9pA5~g$5e+ciYud<7r{l!6)
o)&fJL;@piVaJD>Mst?7)B|tbFSC)zz5|_!((|$~yoy!E{(d2>T8a#--#_Ipq<)s8k{cdKo*t*!c*yu+kn6iq<3qlzbGDAWG=r1YM29*d0;OxdY2>nPX!P6H
W^$4Qc#%k$-Lre3*Mui|+rJH_b88<e?%%MBNiv33f65anDQ_*e(Pu!;F*2gyoUc&$D%U-3AmqDZlSslNdMhKn^g6l*uZ45;IJ{A~Ky)Pd3DBGI%eJLnZ176|
sQ8N}Dck(^tH70>YdjrUl@eR0KE(Q%d;xP#2a{Xzr4DDtCmUCC0B0rOo~iPip-6AYKWlw0HxG_lyO5dnPxW$3iUIG9h<s4KIbbT{;V(7511iGW%VF#4$a?M&
ho&|%i$WR>hnHX<CRhxwbd0`<_6xpljwk7F#p|Azme66DbV&pvqC~?mWSPR`7$!dgn-y?{%%d;LU<9H&V>6iUUP!x%Xp+~H#&CVZC@1}_gjdYjUtb_3hp9N8
rd4+BCh6nRWC-aNr%r%JtZY3Y5c;zPQGxM4`d|^+Inl_}EYeQZcuWE*JVu_yZut>HV(U5hiMB9Nfu=wPd90GFj+r@;_Zo9i?syP*z7PDy?nG+D<WUjCxz&%o
6t~?CJHX9UC3i4>&=yLLJ1z%c!PyJ5*Tu}{HuDlWmH+5_z&8vL&x9guW3zg_1E+^z>zE~&)%U!!ZNG72(07QLOTttZQ|0j%=XWhzuv7PXlF&?J&Sydtq@Bh?
gj72TjSEl9eSO*~R=*7h8=Rdt9{O0vXfV>KP*C!<PG6vygu+6vn6?0&9GNll62r1`wl@$yDk66LYXjk>msgY=rxl5W$B>L0TRj2{w!$j~kdG3|+q@I9ePJ~|
Q>(7${$u`^@C5Tt!!xh{{c+_iVcZ8O8vF1SbTh|S8dt^~S@q^sOc*r21j<_8B@`OpHjRff9)#d(h~G=zJMRMKv{eeZ)%Up<4||+g#?@#5G969&%q6@IsY*qr
Q|BHc{g{}GjMqNy2)84!(4xvq406MYC<&y{8NfQ=J_@Y6(E8||42fdQH5n0@_3s6d8(hg_e}DB?vAjgs#sh5JV1aS@xjq3JtaA<kn#zQ^*Bc{=*uOJm9?8+e
sFbW)_hPfaYe(=IBKWfwpJ2zCgYHHXtTTH-rGPRai*!u)7vVokz6ByjVt>{w_l>RR!MtH=Fe0BEVT`$*XFufk#n~tqH#XO+SonL**#^e6ZdH3<TrMFaT$Y!*
yFCJ){z&0H2us;C-~j3-z3;_EXL4+x`QYoQyzW|p7UoW1FE0E~Fi#m<TiIF!y3a=dCErG0>AYP=HEd#y%VPLtmA-Wvd$GFz9hPE$WBU*LO&~se3N%&QFkIRf
IZbe-LTdQ-9I2C+EBDhvN7IWsF5hL;GVy*7c7o_hjMSOyJ^>`9Ur2YJ-Npo+pYlw07M)y#O~m;#Z7NN6JOmIZFkI5i$CfUYa&X{WU&!3&&uxjCGJVB=Jv}2F
SlRkMy-eF)BBgeLO6)_nhU8&oyx%`1V~u~L4M)E>_FIhKwetMASA+5Ahdv`MMnZLET3fF3?{$d?ikOv>Zr(iwyz_<+!2RR%>Xj4W7BeL(-z{1F>85n2L)5!!
v36or<eQ{d9jKE!i#VKTE)3b-W37)Gb4L-}Ex@wbz69i0YvCadPBd{Xo)KdEUkt2w^Q9GFoz*5E39k~lSVc=IfBb(SrgyAg0nFy5r@JGBuGyX0)3EVXOY#rA
)Pri_&G5;iO$NLJ{}I8^0+7}GCzIP<Du2p3)H-&)G(b_<rstJ1<nAQswPjvtSy_R0P83Sv<BE}$KLSok%ktIsF&%B(nAAZG4pLn2DCWz@fiYpDrQv4})oOIM
%7`?s$%lX0d}vj&+v8?opCMVX!A`nacSxJcJplu<<D-4;Rfe3SQ=LntCWLBiC!O0v09J#n8E!dGOJqs6QlfN-1prGyG3&=K$$sM-f$pt7An@M0I@LW~<xuMz
os+@vhO&A%eg1BgIhe*8u3XJT1hp`!e<qHW4hd`HJ9)Q6<Au|#kj?V#tJ`E><S-fZSpW^bz7qUgcfB+3J3*75x>9-0NxF%d#gzoPfaoF2MAnM3>$$8GcWyD-
nSRw%g5^%GFG|mFm(jh0>4nE?;qf)S3Vm$ROA`X|yK9U>A+cyx<&5PYM1bXm#h1Og40oN-1RWiR4>>K8betN~(G^#ucW$8Z8-g;~_X^*8@4pKG`}l~CBACKr
Z<fUryi0Vuc&Ij91e=>M>y&1?ylk0U1kx&w2Z1bw){<=?bgsMyJLHGz?(hQjc3B5ywmk*)AnxO3)1ieKe_2hQKw__2GW0l(qi}!t{@U(j1WRUAsC8n+T1Z2+
)P{DV?C0o5UV>Lu1C}$6sY1xU2g8XG0b@N_WA8z6@7%n7F_R$yS;~OH!bcquP`UHZO2+9KeG;@j+(|W657Ase&-!4nJ1RT5oij1Fii$q+%I%IiQo?Hvpg|6@
CmsR-i4dIti~EO|E#y0UC~nY>;>SINZU^+I^TnP}*s&iJlV6DY8m5{ZLLyXor9C5qHalwnNWvR|2aNJgt8l9uqoVUEg68<^CzgY3q#@=*=d|Mx55z%yRqCX!
XSxZkOFwOGO;;SHnx#!X0n)=OcT$p4enFt3GOG|&Kr5^B*d`oN+8h0!^*qWly~;VeNgaH$zp=4$LT{_6;pXe5Ib!ExGNoKA<W#*JX#6Nx#SG4IpgGoHf+H>8
vsAoKR?<&g+(zdrh}%X4f0updVVcg82?WvP=DP)Xt|?4~7IGel7-;^~z6M%qB$6e=xv&15NfuD8e7FPe)0Ylz*_g=;7wqyhpr(QnaxFZa*$mIN8?6vkH9@D=
uL|OZDDa69+%S|q8DJgad<r~~h8<aeLqnInlupq?r8Biw(}pE>iEdvN66IsoDoJz)Y<!iuAvUExD)liI)h4{tqKpdjjJ|uZI3kZ}RXeQQC_^u!*`Xo$H-g4m
237hZ>rv)b3TpX@gxI=dz}*vH1ORQN2Mx5y9X{>~u&tff_a#ZYy#hr@U}Iz*bRmK`){UJzCsrN5rJJ#YTRKmT5xUiI^h?G-j)bHs5XuIQ!MNrP7e2XBD1ZD+
1x%is9I-wD{=*QT7=h|1<Ruqa`s|_w%zDP11(bCrVtRFg9Rq0_+B+eP@~qrq%p_{Tl9gfGJEDiKhm+~e#MW)j$~-#!nkW(==2|(nEkB-?N`p%uFO$h111@dD
n~Oubz-}Q$j&`n&HzR=Nbda6pAa=k_N2yx{zYn7Kf*?M%4z2fRDpf!w?S1$7gQVJ&xQnL;`;h4KbD~qPVTN4~G*g>`H3Ge+T{UFvj5(}@pOBg4b2@2$R1zAL
J-kyb_`wsv@}vjg=9NGh%{%!Cwqz?rPM3OEla1eh#PwiJkh45c&sJQ>bf^nU%s%H9a;uZ($Sh#tr0hKsY+}JaQ*ybBY*k1x{hN!sALm+q5b*iDV<%A6XlA?Q
M^aN-ay(qqrn;<6t1=Jnh5a&MVRnE>1qApbz6NxIziQAmd~k;n=On1+0U76W3bTZSX!}t2XO~@n@3rEG=_x$5O^Kj<f(#OwZS)PRQp-Mr*?pyjV$Ha{0=G`3
hCC|iudTR@Z7Llh4%Ce*cAH!xSF&Ovw}LafoOXY!%vP3b43{H1?^$`;O5IIz$8QN*ro{>6YCi%JC~{eH7mvyg%X_Cb)aFmW0U$}$agOWyYT$|Fd<1=lC2uu4
DyQRCbwL!W3F)z7rNM_-xJ+Nw;a2G8Mm+;t5XHX|FtQ}(pSTRN%~}PA`}JkY;9Y>Ma&h2t-Vn6EkU@<H=--kul1)R2%kVsfmvD}yREdAA%h32esWLcKJ*up=
Fwl*ofO&UYVqozh$U>$7NB_^#1AvrrDiKD;FH{xwO-1Tf>p&K`!rQqqs^K&p`35t~q`nm}vt<a_@WxuxuSR|BO&XW-G1)~Q*W;SOcSoA(tg)&<5|!85(j}Mg
;opy+WI|xf|Fv5AkmmjE3L?HHy#Ys{Q!a9&VEW{kRn8Owtu?NcBZWXy1QBg%OKQBVPcIpXK2nf5sz!NnlFvxx5TkRfOEI_*xukxF2nxLuZ7U)-*4)9~ED3V@
+5Y9aqCwGLBlJbDIsRz|B@syILV?Hrjz>XWcbq+SOaJ9B4aa?szY~U%b#1_>Jg<sjJbiE60}yC;b<eO}3pf*+pdlzCksb!Q)->xBIcyBfW6Se%p-~A@o6{-s
YOI~OLL|?xIuw~Q-oFWhc>nR(3=HTSA})yhMQR6Ne^X_eY$fC13!iJAR#Sa$e^0H(aOE`V!F&5>efLhQ2_(KAB^7V3=?SJLRy_+N?#m6`BE&javpy>jg(u#r
X})s<HM2lm7TfKpWB|Lbx^Qf&lZK!q*gISHw$DJg>}p^T!DyLjFPK8U3Zg&kv)6}ck?vlR$Z!i{G1BmT9hK)-)FS*A!5g+2P8nh>B=pf_x!W_I>|<L-&hg9%
_L#f~h*rH-+r~Tsazejpln1{R{|hMR1z-wj*>G^N%-<JtG$8_qu*5K4TTj3SOgE6Z^twMZPa~G}Ll~>K?x4ye`K>8F^H0vNWpvZcv@=C2+Db6ZE$H~PInW<d
uX@wT-=jJ$rWrmXL8GBM|IB@87kXPWh<Mq{oi7Dq34#E#WYRr)--pqr-bb+pR=%h9v<`n2WNrkUtd_1lQ`AgZLyEBQuQFo)KhT8R>7$Qv^=rAiOF+?4@yT_(
dm}@7J_3lhKLk_qd>MssQr0Z#2FaYn*?%(axCAgpK@`aeqA?kRW$fx*@TchN)XL%q%EnRA6PM3^R|YZ~ZeUlvV#l(H%N^hjmpO#H=?@|-!9r}g33Jd)l%1kM
D|mN<gAB=1SO!Rp6JClO6v-FfiIi-H8|HJ=WUonHyuJrg@<eUG$0GvOhHP6p<kr4a&`y|b>bm0lq6FaosX&@czr8aI&OgO)8y^jwadl7?X&9uiTQ6|j>TjA4
yc}7^j;#!Cm@)lB2r(0*se~ayN&Z0}PazmfA9Zv(Qq1-*{S2Mwy`x8~EjJ^_)?2jW#=L4}p5{!TIz2IAW|b&v=$wRvnX`&n_}no}e#Js^@L%e#k+-cwp6wHv
<w1@sIL=CL6CPc0<1Y{|ukkG;)U#z<2cFJ61r)=a-NI}uX~fp^5x~^K$bdH`?EvoK@W0PhBWecF#M$B6_RoInQ+!}q!vH#P#ZY&g@<<fkgO=Q-zJGE0KdgKO
EivTwjnc^sYY|}fnC^EFom>1MIL1%=T%o!jtKTADWHWw1(26HF|2SG|PJ?246EUYR+JD!)3|a)wZ(BJhP<uZ~c#CZSK4oGA|4ay1G|eT+fzxgeT|PjjPdXAO
UOL+W!c+!CSn>PzFJ6r7zko#Xy$Ca)Dhr+pQGa}_dLscyp!#k@z93PCo%ktO1L3&Bfh`S=sagL8rdhd9bKc-FRQXQociyp#J!a9KbPYZN<(MY;9Tu717R1!~
(qk3%t`Tc|cr*SP0;gi47`lFlt_14x{YPJ*6Xk{1-&l7IV{p>7FI_urXEAA`m^|343_52%-<*yeVks`$2Nn1XMi@n%CYkN?lQ|6>_in@_Me^Wpy|;Ivuyb4k
D%s*^sD`83l><VOpVvOE1Ap@4RU_e?AV&T3eLclR&M4||PampOwHekr71nPLWs~ykHwuyK@s@EZGR=gymQtaZw%q*vPk*Z<xV-^1i5B?IruH9BpK!gmpjzQe
rwlE#V$uGHFtmgL;iZEo0}d{hNLWk^tghBM=f?nb4SyX9)w^|R3dSWpB|xSpq^j+!ioaoev19OgHFZI$s3S9z)60nsZL$tA>;Djs^vR8^N(g++5BV6m>jp|=
iJ(;4I2p<K@4g4r-zLxfTe5_>Q4I9{#zT}GJ@FcBew3DG{K{~1*rAJEz)yv|iYRt9PBBx19u&G?uqo*=r_QgmJ}Xl;yi4RLv{Lh?lOnw;q1c8dsvN_kv#_oM
{EiIW-)+EYge^1Yp<~}0`w3djxLGHXS=uz2jC_1$$jI{M<-G-yES=CQg=R`bvg}<H@%0$8OZ2r$ycy0uWE1!w=c~sH5ycJG4Qw3w<Gv1q(X^uNvYbhhTmP9Y
nd_H4C{)dbhT+D&AFHIm{B%r3SpFvrOnciF&M$jXx1)v;j=Vf(+w|{M*1i(To{whN^Ro9SRl|30Ccz+7KLO#v2mEY{FYM<TTe^X6l!xagIsQV0=D~QBEgQi>
hVQ$Z{B}oyfeySbqIrVgG{DpcI71%bN{-E^I8k)#JqGg5_KqH6f#5&De%sPN1J~aH$g_Y(v)>Y~l(y1IyBP=lQxPk?;6o}+a1nfe`E-FYW{$Rd`Aml0I8HtO
Db|S-&emFcl0>oU-s2-y&M?%+jj!Zj14SB}Rz=ebU)EY0#jIIZP63X!B|X-$>PDX8$HpkxagtjJJOMEChRSI-2>7}~kUNk~wjrw=Pg(&R?f)BNNFn8voTflc
nHBiE092cD4Uxa>1teG!$j0d~Ihcqk^1c?*eP09yX0`fbG4jyZ4=@#Ykit|f-g)+vO2{YR^I=9?oy&)<#pP!bS{<%}u?z)*g^Zh!!@HG!#yk6*yF06FNw2An
cjgO8wLVxn6e(C?!uGI~)@1i519JQe`@$k;2?(m&R?<?G2U)Y^w-U)K_)Kk8i7LfDy#(<R^1)8I$1yEu(_zLY_{<Hy{5?G3v`}*eLucU0!E1hpmG7zoxFx|i
Z?gymH~V6j*63%wAon@vo(a7jlM|0KXjRyd!B3;IlcZB&+1l_%iEXKfzPsmI`lxq+;X51^G7AGbOHtgQr*o1m(CY^;IDh#ic|v)tJp!o9VeU4i6UkomDQ>us
LIY2(TY3d6_NL&D75q3Y^B^X2L!#&Sj1$B|B{!(DWfmxWAaD`THqaX1sW!g|Uxj7t2S3u<Mz(UUAV`1=YOw@+3wuL<XVQLkBMbXDO!7ZyU)9&D={2goDY{FC
wfQx1?5xx(WJQ^5ztBAq7s$XfWt#tk92&)+E!M&gJOnd|9=8J}^KD>!os3gQ{PI3})!OS<mY;~o(EkSu6)~S&^AsYE%i5F|z70!aHQ2;u{>BNitQa^ZSAo*J
rTeRxfelwCz;z{bhHn`0+L`8>qMgfVv3Dq~j<zni3LQf=1$-{suEZt09l1c8rd!-hhrys<u55*HWqoaD?t;0<rx4xt5NKkI)ifPe>ajf+z7v>bVRnSUldj)X
ohGlRCR;C8JPDY2AI#qaIBY10GOr@g*+1SNl9F?G&}h)EW84kyN{fHBJy9)1tE+yu@73Fy<F2?gWeO^>u<W=f96s@Shmtk?kQ_)!ahDotQ?vylHJp(D#&!Xw
RLl%fdk{8mQ!WpWI^?n<DJ&J;iqt{7s2$11$flv^(i`6JJ^=^BZcaF5Y&AEao$IUI513N(+^q`-NB>6XS~ed%$Y@kt8rGgiHjW$|C_~*z*^o?9N0Jf7At|=I
p61j(12nL1?$G(3zWxnzUfQqanuA|lF_~_Q-mJVU!36TmoMFz2)mbb@$%v^@;<)F|w`xLhvbLmmdCAEN%m+L^t#J>!bQaW54T8H9VXovIc@z=77SN9^H<kf_
+l*DOP~8JB)A+$zxbg+*^Um-zB-8-gIzc9wjVi{y)Z$_euX;MtSMc*^8~MN4*A_j`lKVKy{3o(lR2L!EULxBCYmU~Og_H<Pt-s3$a;S|YP$Qh7l$zwfq`YB-
_r(2jja|c?GSL5d%7lZ&dVk2@%vw&CH#)8J3O2W`221*_Y^4@7%fO;lQG)y>DEEwN$*(wpNcFx587F~v7;G<T{Wi2BLpReGI7)(*!xB>t+^GWrLsTpr@!wGt
Jw=!wJK3ij9^fKPOHs#h9GVRWEWo;P7(62zDPa>XXL*oP$5mQde0S{*kR}1z_Nqz9(3-Iz!5!xY%*&Ze7m9GE7oBs&Au?cTy0rgFg;OJlnytKX$WpSm!>NTZ
-D`1_K-@-A6!k3;k>+5KSZOSKm}uR~Z|$Ag(zP=^&SBVyHT9J#pU*r`^f5Ai<ER}yPCweFV0w|66Tm4=tmAx{<&X~qh$wjO_F@L0?q+_usj4Okgr{j~GME#V
i7Zigx;!MdmnzXm|H-xb@H`Z=`5hQ9dg`C$CErXJOpGSR312NQg>36k*KkPph-P;flvvsqW~FRP6b#Sap%+HfHuD^MOeq40!rQ)qWu5V3q-&+OIZ7IR;WTic
9C*0~j3>A2!Qs&^WY(>5thOInUuW;YAM;pir93L0pEd>+<~c&35;{ntro1x6(-J!m$1D)_q)>%QQa_kO1jwUz98xU#oeZe7<gT28q~kvx!pKrGcwwWZ02mr`
KFhHwn-_3kr+>W?I@6dCmNrI?b}x7_x=AzotXyR6Zz!csiojyAuqeV{?2g1C=4R2wsIpKwr7Vu`5R2F@oB2HIUxQi?J_F1?OZxD;f<xp87FGWS&ay<3IMwkY
3=q@3{|~bd#LK5WnnfnDQ5Z$|IX;^De{;R%{#8Ga;3x!}O8}5O7DrAtWNVarNq1<IU_*)89*oXUce{#8$RD;Whi#rwZ3riDtG(#l+y<NGIS>uh9S4PD`6+V+
e1Dg>Jpt%7DItZ9|CBo*V<-_dcDNimf#U*H6emBHg0>je9L{ve+ErZQ|H-Wv?)!ZKd;DY8gIf>+m%vJ5h26Xgt+727{$FTP9y0G2=2CE5gV5?UKV!N$9m|gB
h#bBnKDjqBOSYbNklNEDIE$jib^&BcB9R;#jy-oirE#73hr{?$(yyo@Eok|v#m8W}jfy@(2%rdF!F_qdO)vk(YxYfl;Bu|WiV;NID0>!b#Y9*jmB2TLlq$Uf
yvFwUtFci83Vr9&eQ$Ru1{$&5^(GH4E{F*Ybn%qxJ1I){|H3LL_34V?v0VAZB$jx1e_oU)WPnWYJv`_5XJX)@SP)u2H?Lia`A$<b*&wL;7iSDLc_F-hhd<}B
If~q(9f5(rSvKqmO^jR{FSQz3s0I(`lT*7_*;P9U>u!A?+BfTG(gDeWd&ARf{mg&0w$uXMy|<tbW}vCw(#Z<b*1j)qBls!pj2&wim(8j{Z8*LO2fh+(vgJG-
4mn+{M`X_37;krOF@gfW#Br)1H16p(fvsOVp0C;(>*~_uJrcv$=wsX#VcE+v{vw>{1UnmA4oYEkaSsNK{Sf<Ct}1QMoHi@Lp+WT%28+RyB}nuj3ety{@hB|b
Rh0S03~X)6f)u3#+rlM}ZM^|Qf8UlmW%IcD?#pVP;{9_2c~8(i@WHQRp2d(@++6*Far+e{kmg`Mxjjg{={-#|J<N@B*4R~@-7u)V2|7KE+}HgZODu2I&TW*P
OAgw#W{TTWsS)uyll2;fNw_+_RaNU?06yn^<1(nUr$wFvg**vv7C|OQ6FjV%EMbhSfv;D;^qR>Qv53q?Y9#32)&{=vg^;~LU1xnc7N;crOo#VXDKUT7^&@MT
8}y%sIS9i#XeK`ax#<$(A#tyB*R<8*3O>`T@Td!t2_~{`^DM$vGkhO*F)u`vg4s#pUX}WW4b81KYW(5yT!_xq(n!+$h?qSKm4@ys7!&LHIK~+x0WpzIr7%3m
Z8z-IF6hgSlyu__^}5^+>90Y>!!-2_2?2R~iI0ejy@oN<4~U(ZJ^@y$60ak#o2C@N)={mD9pP37Kc{cLB;q%B+_!52lMamE`DTCKBh6TL{Dab{s13Gm+cLtq
Xyi5Olk+}20pcAOqP5-5kR^3K*xIiFS_jU$Tr^j<&?)5aW?-~P%{FPucL^aVxcylY<ZQ%RrNW$~=lMFO+I0oCJOw6;C4=xg#lpH?@Q>P#!KRXdW1=!uh`F`d
M5i+*o|7RF(Ujv;bmE%LhmJ&gyaXK__f>(bERX8eeZCk8c(Q#Vu3wTwI^J(G6CtYjkmcD0pE~$gyuMZpbgx?T4g$ZMy2TdspH^UoFVhl%C@uz$W8hIDKJ(-H
ya5C!8?BFFv7$dLY~*pcXo$=<_rRKsF>fNsokkqSX$0u<NG7Lwi{vdV)*F;-IirlVudRIaA~1@ZM7;}{jLZfg?WOq~+Xp(-t0IuILNPsxI~%+uV@l!@>$|PJ
1lyNSe<|Dx>yNEPq)b1h!e5P?Vh)|sOu}8gC{U#Q+&TV$pswM;%~S{@7HD8F4WFH^-ZLtJHQ_bCOLP#`ag+^`Q~rgLL;DL*h=-8asp4eX?~P0VY`g(@LNO9W
Hf>qKHZC?9ytb*Ee<uD{r@?+-v(841yVS6Q)o!I>fy0_$8GmNKK(^B*zo;U{UygL@Uq(F!L(zVk!YXLlcysp~BUUm4siOetFL$DZJcl=+cVkupUy<<0#Bf20
y=p(*_}Nh}B8=O%4d;o@mnbzYJOSjdV}1Z`bD#ueV+tvtD%);IVYu8$vaW!O;7xcUuG((KA(`V<G7%p6c-(6wp!OMe2i_{iXyC_JNxuhq5Mv@zVlm)!_60^=
JA!8tf&>fvATZ>#YuWr67&oR4^BMV4qlxF&F$);i`f%lyoA0Icpui4s_O!c?UOg9cpUN%)^CHyiBo;xN?8H;bK%pRANzf#>T?NhTL9F3q$9y38Amr!dGJWHH
5VZAwH2&zj_xeChQ|4yA54R`Ix66DoA#FN@z49w<HZ)8_L)52GtW>#_U@Y@>U!8f(on40+;LCCtED^)!Xm6xzT>$$`Kyu+~=(9VvH7lKmeoZ_$lDvfLk(L&-
b)1&Vc9n>;@7DdBrH)tS4`z1mUh{4D`Rs_@vQ>q<X)edCi(wf~KpVV+IMo79c#sy|aZJfvqlqQWd8;FKjGbag5ZFG^RuhJY6w@4zP^&<I!OUES))kv7#inJc
S_YS^TBN@`7ST9(|JR4)O%2i<2i9Z1dG2Ia=}fM&CrmQNK1+{69%!Y09F;oWQBMUUqKN7wPCqcv^e3IGN{MkmyLkpWZlfAOT3l}$$GH8|cX^ClW3=|)6cwq%
HenIJObQ0qaU@?;CicXk_QnR5DcpFP_`q<B$DE&TI>9OeN<@`je;(6tgKF}r`)*IY+2%rk!v~6kNt?iUshfxF>I<v15`f#GI-3Z6i7#=OO7x6OH8Em7?o&V+
{Zo}`M3#1}VVW=xN9MX%vtKD-Er;v<l$Q3U-wVzalcVumtFhVS%aUL{!_0Gz%m!A7fklIsW|KYv#ReMM&!sr@Au{n7x_o3=-pSJigN#kns``bTmVDU2@hR>0
v?4(E@?pC;cXy{N{RV5WBk|+NwUa+-xjqBazGuO*7xrTZ9QQ&mTCS(MP^P>q>s`Z+xcXsv5}P5qkr`zTN6+Mq7biQ;1<^A@tScAN&*1DTZ5~ZnJpmYq@hbg}
CbSg1D{Rbqer)X70RbSc0eKE&OwSnk<C6V*OS(g(^DPvjSlVlC1XRXC>hu+g1}4E_i`u>cZquG%rg{8`w<~Y19+9av>eux%vG?Ah4^0VZ!`nQ5292#)quru?
0c!>?b$haB;9is_j}QWUmsN4FdA$L(3Sc?A&PYfTwk6x87U}$xy*Ud@vvNM?I3x3P+OKWl81K!D;2O;B;Q><<i;<+@z*w}lXf*cbGqlXU2)FTU=xZlRZt52b
fG|`Oek;BRlm;kJCh$iFk<q&Hm#R8uCHUR<vJJ74eacgH)*lbb6S=o@EBqw+R|7nrWu1p_o6wf%1Yza_8{7jBX~c50Yqb5a?hLJRDj7oggS!K2hs-z8jxPqe
)SiYgJ!~h$o3}@u8t){%0TaB6CpGcHm4JLW#k_J(;le^Y@5g7p{U0o6r$#q8HO6tw?>8qvK>t@59Q`=>NZ>J)4Gl=S*8##fEj?~V$@iUNZ7EhMg6GZ-TyIZ2
r8bB2p@F=$vWCDRR=|9>xV|nMS|YZK+grxU;d63IOz2@!AWCjwEtA1K0paNO&-Ibku5sjes0OteNq4>J2d-B4-j}s`I|sWYCU0JSmgP`#I1Klol<+a?Efjz(
1k-^Dpbi@JJTlF;PIWkttI_m^{~B$^H19&|x|}b?W<7!S)EU2E%s|v>HxOcspNg&B7`*<0|I}$!gz5PPU*~Q;xV!pJQH;Di>(G5-&>O-z{`DRu$q}e!X<y^i
o(rV_9%R?-X{L5AUai0?r^}MXo)WH)j%z_#y<ZPtV7`JZVLn)<f8!_vA>qh57rK!x0Dw=uMEZ2JqDJQLu9WKynDer^^12v8JPL#PXI4VywL%t&@KPYiRpZ;Z
ynTW|EGLtpC|7NbJEO1y5W#lt4YB<^4;=f>ZawyS6UQpthLmkNJ|-?nLnL*Q5|h|SI*JD~(6s%1JiQ<~f@VJ5PWP~5PWZEr##{Mc0BC>x2y7SAH}pejJ0i&M
ug5oJ5o6}W1zUD2Ox!+?eTk;h>Y8={!~);D4sjPBa($K{*S8Zu-w#nh{&{Tl8MMl956?qCzVnUz(OFt@r%7&z8OacnPKL3Gw^GC?SmekV_{5?<1gpyu6vZ8m
))j_gT_t?0G;~PZ8K?+AR9}9f&|H2hYmbD2@tCi$ceN9yscD6$AF1jz`ruWo8QMp%l(ahtT$|@!7{39GdnPCt&jaZNPD~pT_$xGusBtqqQ;h6=f2g4Qq1k#A
C~94VX@5a7FkyqLnzzRX{7O7$=t!;#goPY_V_iT^X!Cx7<6-M^Up?nx?#7Uz(CY}2Q7Q6TDvLZ#g2f9E5okO7F1+!$LPzij?||4n18DxfKP*f$Sd@a>2kx2C
tSaS2cP27KqW#1$$W}LX^eEN>1HGCn9@Jle0x`$Dbtz2P;x?i3J=6}smAo<hNt<gIeZ(l@<yB9qJ*>fJYs2EW%&hW(*6-3Qz`MuJvLv^FQG4c5mpNiYw>{nJ
D<8ktW;O4psY5=VZA=x3PnD;nHpbtWVSOIk_$45dM#J_NzlS742D3g#F&w{Vou(*{B8<CRX5&s7V~hc^Mm@;hzgI1s@x27?eb=o3^6CB5-HZn+X(4CH$zQU6
1~(|nR2sfv0P=>JRC*8uiDIfdv?9n7`H2PWsp+3f7XD$rW8x+~SR2kui{<_J$h1h8bhX18Zu~xP1AETzitMtiVR%oXa?(0~YMhoJTA$XDDP18q7BfDMy@aTt
rK)$u+&f&zt(U#Gsr|aBp;qt%pRT}5=K#Pk>iX<7B8oY)p<L$aZ*PW0W~kCTBuBI7Hq@07zdjxCoKjCEaJ&JZ7~&?&Qm;v*0+)8Z6JDo+6P$*3WWsd<OE|(z
kwgEth|OCQxROJ9oPHm%E-D&JRK#LqnPWy~9uvL_5*jY7ei4gjom1fU%JT2!E(fa00y;hJn6_XcoohyrieZHW{W`Xm3^)@S6I)1{qKdbyF|puck$`?*%sYZQ
UXYaDtfc$4Ab%u^GFxvks<cS|DL29bv~v^w{%M|n<$vMXL+3p+P?|Uw@@U}thtm6c>bWFbd%XiVM-w9Zm`msFX}LD~?hGhd#FsMI;=%R>cvA@fl^O<B(SU+1
sbBKRR4n{hd`0)a1vk^ev9+Ywd6TWZ4Sd58)EguYoek5G`860xXSp~Lf9g`KW#_JP#(X5%=W?Tnwvb`E@1fab3UQ$YN>_{Uz45F*O9CgJ7rR)OAFEj=S`Ibs
uE~VU*bv^Hn2ibEd2ufNgVudvVTsg&s`&_~UJHB*&;Whyfo<&7P3|n8(HM@kRXqW@K+9U!RoB_TeS4HiAn+a3$#;8k3<R5W7W8x(9wMzLFUR6OfZbAa(4GE8
u@&W}If`Mn+({V$C`kW1Z_w6#mVj!fr$>D2a_i3On&-G#h*~Y$j10mtK1HcO)`W04agrwxhtA|*v31cwff7!ozZ*eUmy6Or0hoeJ;4m58Xe;JtR%3l012#5*
B5~EiEj|xUN>eNWL7_MTPQz?eEo_wZp9KP_M;a9J$r5{WoRy48#l!_Y5eVOdBg+4c*v#2r(uZ^eERH{hvJUo$g&t}8)){Gm@46j)2x}Zwx!!=+fLGYN9h(ls
t1ZSo5C;ANnLYupeX@?YRV?g(c?TrXpa$YLcuH{aAU^wG_ssY2gBWW{*$<sV)1F$m3i5bY*}lRi3>JY%@pJOILQlJ{J80eUoF)F9IRIGm4ey=`zwctB_g>_A
j)UaXmu7fiM{Vl^>t;nlmmAb4bf3J3y1mss^W`b$`1pCxJP8ryD;`tp`wQ(EZc)7>Kb$I)I;Moj#<7U&F!W~zPffagN#iede&R;=>l=w^bF(IQx%lr=YZ)TL
gFFpK@hnDXTvR{Q;$`;%3kQFXwVv=FXM|rmVVmvjL;v+b#G?R~L3bwr;dtnD3esJM-HD7X68RnsLeIN7N9g-dkj!;*1*eh6+S-$NG02rGGlR@O)M3ItzM7iy
Lf7RosD)8{4V=(e(wZ;PQ6mfkZg5d{1=BiMju2Xl+YFw)kqAg0Z-ir(=GWw~%+OKjt?O<25r4>v6>$~8Xf1>0Y!^8A;llmTR3HE%-(%Yg$-WrzamCz+Yb92N
;R>nEGV1sWdmC4@ll`Q}7)h6Z_>L;>`I{$Fj3_>i&yweyZ4oSxMlafdYiI-^Ci5z&yaJ<x<~x{P@bpmo#Kh>uwc-I$3BM5pK+5|<D%>RjG*w>e17sxFDF5T*
keY;JKs@ga6>Kfd=MSHB&%G6QQ9?h%w#p%+XX|?L#+U_go|`~*=FQAMzD3@fd%I~ALq+EAbUqwsF8a_8Lu@>B0g3o$O&Lptm#oRXGd;LQ;=;B&oIH<fa9@c4
@DqD;o_`fAnISs&jkDTBU=W-^mVl+$YpcT%_BnLgZbEmDAaH%RHkc)!9lBxEJ1ESxi~i%8?XuvH2>QpMvYr*t8VYg{XVk*D!iIgK8XQrCA?$eDb-gIBkf;mp
7XA)<5<h|eyay{4OgGvzQ{`2@?~Z+0fPK!0bqLkn`oJ;v^W7NK&d=*XyaubFA~(j;Y3nS{C(NOq84(riw5TZ_mpu!h_k@IIlspPA)7&+1$hPL+9NAZJ0Dv=B
F&g}j^1%K=oTE(>KbJimXw_u?&>kirScT)~PAA4;wCZU*2|le245ijx(Y{B2LemF})IN^vP3kicG`bT@cQvAdD4kdw-YpWdEwLlr7>rrS9a6(%?$&pj9ErwR
zXraa#k!wLd4;mBR%R*Of-}tC8}gQcmar$N%Z2>HUTrH|!^L+B*$97~K<Adz36S(`0Y1J}m+O-tL_gP9JstRy0!nA7K8S`L-7z~{9nAK5{M?`{%t)u3{j&FK
Yx;C3z)$KJQDSXk-HJ_B$sSwwkmX*sDeLynsN%j6<}sXF7dw8{1{!zrWWwdPyBCRA;_sgc_Qk*>6^8Evb=8-+v8N-=4YmHdX~o#8ES3<Mmj6JSgYpK8|2zYK
JucD8Ay|Nn&Gavkx8j=a68HS&-wz3Remw=9eC~4>S!pA&8tq^yp1U!kL&%z3oc!{v$FV}UP{X|eSX8{tw8oyjdEBz88pvQg5S%1k`aMblL@_4U{v!M;q3F%a
xRcxKZ&$Fz#Dk`0InUG1n?y83-la(+JSwl|wIk$vwCWbiuFX?vyP0fs5U}M<x@F;)j^jZtTvr0)g+HTL`(xU$vUAO`(bRmqOoCC^Pc1q4FuVd(t%u?laDT6K
=5l|L@>-Bso$qXf>RW6Ru18Jrq2*vkc&4_sXoakRv+#!i3r@27YQj9BTi^Yr-YPo-x#sDrk>CuBmwi$!>UMN7)?9A_WZBYI(J?F_a3Ei_=I(iaw|eY3jeYro
HUWvUrImzC(GAJ^6k|T>aR`?=B46lKbylgRyFCB7kWjKwVNjbW6uwKI64AhI>A$pdpuUY~SJln9+gclABW&<96gEOt{r*%6ojwAqAjUOQ!h7yu{t_Ahs}A8&
N23c-%Fr4{Lz4DBQ=G_Zsok!vFu~aDxC8yRf0R7|tRFnJ@B5EL6x-ZdJO^|@a)F8W>jh<@QYDN1@Q${WEJ;c&j}LkG8Lk-5#(1XDdkUkJzwEEU-nirgC#Ov8
7XnVd{olE$x;_MDLi!tq6aKq9mx;Fit%twCoVRI7OxgaW@4U?!>lFrpX*4_>FB*g{`PDBGw&a5<8h2fN<I_Q46<~5(Jp$;ojCA^qAUH^&X3IxWXsB=>E40?U
L~7pCdCRRPJ-w=p+>`tzz*}Ifo4f{VD*qO})TRy9<ny70zW=@gDy^>RcBL@4C=zityL;DK!PVRmX)$K{eVHLIl>T?%r$wBZ3cLP2cN+r_eIL3SGJcs;yK-B8
_-r7#y1fL6YDq#2>^E9vQOV)G+3j7L0ipU_PGFRH_lYHI@wVQW;?nqLkmQX`Fu8nx$X)f}esE#n!AtO3ea%R`LW-8Q)Qhs)XXq)`$PM*16$R|Glx+@8ldS{t
%9aEE7Q5WZ({FV+87W2`!z_4PwbTVrG(i0sjxcWCJTvVVV8M08D86&v*}l%Vt*Q1SjNCfo3j)+in_{Zo2^QK@B`t5N$fZ}+CU4Cwd0k6ba^dGpDEJ@kY`zIM
#V!toHL!XyVp2?(EB8Z~ITI`0Q8Dr+V?BU;$``9=_cZnU6s$?#QCkL5Vh$sTe`8c$>{dTSD;_HWJprdyl6SMbM@sKl52FV5NArf_<xPq+r03hUxJpe1BUlOk
!D8-hio=IA6$ZvpqM+NWivO0%6W2i&jbgn53@m~b*$BoUYYQGMj>sWqbHiF846Sc&TnWEH8n)|Wc>;IW&)Z3KpH%G3Kr4M?e7z5mm=h&a0+wBWI~;c^jg;v`
PH;HSmhs^Q#`fk~`3}opd2*q5xkMaweids>M6HdmSzz5w+*BMa0&t3;bj1wX4YfxFJ&-L5eq8^yV=|pct$}i*m>h{^972BS)cOd8y+U!IJm@ycPN*|wpCD43
(O4zER3&*W3a)a#_gdxsR|vZcoM7;0#cySZ#sJRCwlt_yQ0u%ta`GXe(bw2?b`F54W*8qJh^qG978>^LaAEx~?&N~CQci^<MyNaqi3=m;YZUcN00<O!9CWWK
VVs4Tm*!gMvyL9tT~bt0=`dq%nQ^xLWbo{7D6A+14eXP)4nn^I=16`#VVi&%ZeUazFR8byb0+dH9iJe{S2d3=X?zw$qW`B*c=Plhn>wS+n)$>XI+ym%(BO&n
O;Fo6WUxeKyaf0l&!^u*!GdY<4kFO#*RX$TOqIBBINKaP*(=`#7n#Bch4Qad$dJ2+ed!R^#q2L!&{;?=++(S`ZoYyl?132|%i(^rIrupE8NNtUZLm9cy8Vx6
yjf_f-mdm8l)Sa$yZ_kphq`dzj{Vx1fL=ZxhA-qKop6|?yz-;ZouxKZm)-gK`9UEOu6KaF2xD+Oo5o4n%mntng;GzPEw8ef>KdLHmPZ<$V^doSEk}tft&NbO
{=G5IBH(Zr8maokh}Q|3|A$)nU6q~f_u5vwk!@hCY!1hML(KEN0VYDK{&Xv(s|xfD&S{GQpRvFqLYld|B-5*rIl(D{7IO3mvU7Z)NEKzR+Pxfyq4_p3k{yK%
toQqfKnNGa&U7fLfbPdTPCELSG1&M5D&?`eN(ldm&zJ>3NWg30Q2Jz?srogo_TZ}l>mF2IG2Ie}nSd(JYLfQ~kah0pFpT0J<gK-2H)7;r%8SxI1%SkLmtm%Y
NEq?pFiv;}eEyzT%zw23H0qh5d)?y%Rx(JEho?7C!iAg(SfN`wCZdJm`FdIShx*qld80ckD+sfSeHI#zT|TYd9x`j1B(L?NidZDYc8<B~E&7;k=%HB2&(*jR
#Wim72^%b3PkUu^!13HjTmU@*9h-PbxxADZF9mY`{l^o+6~LF&(Ac{u!hMztrd}x=UB$e%X(tij>#MZG-C*1KxGF<r3PKC67%Gl=Jq1!gfyfFv8fd#AQ9MBU
>&d6y?bzTI>)o`tbiDQ44lyUCQy<=K5M#(GMQ$ce12E*HEooN5{9T|~6$d*Pav`oD!Rl<^at%O(D#>M|kHJSUiN2)X^=!|o?-G#THD2BJ!!!`ASD^{c1T0y)
FP^+3N#QoBR4=@V(KD&1<fb7~MN-jdJOOG0pj>Q<d#EnSM&cm?k$(d^oM=F9K>fdDdYZL3oO&V--@SaVfwQ%<93~{Y9Lyq36XqIA#joXCzd1p1uXVZ=BT0z@
(n1e5!VpwSN;$eVLeVKTIIjjUa@D2z$K{}}Gz&xhNKXttm-ajX_U5H>98GSbhX8eU)Re=nkMKWA(ha(=Qavt-?8JzAxjk9>M790ptjFZsZgY+Qoh1;i1=8>?
Gm5<jyR(EFR=C;Af-9Ak6<O)hOdX2qT{W6Lj5uHyk>);<famw@H{R1aUCmJj*cV3IX`33*d`Sn~05VZbJ$1@+Le$*Q%+#r8IxQkFmGIFzTrF$xzYTj?X!?S+
S7RJVI)qk}C*FBJzil^pYVf}}l;K69kgXSjc67TOZ(p6DIiMz(u;*ia^z>GX?gl37)eXk~m!_5NfrxklVeb>ZL}y;#-S#zG-XfYC?7!yU$<vYpk+M7i<QI+v
GOVc(_?j?Rn+9~FQ2~PE6MgV6sL*prp;Nn}%o@>AAl=2Tm9BY89+!&Ecng-1Hah28Urofk1c9bz`6WGgxOPDy9N(Z6$hO4>{Kv`x!KLDc=H-U$13hq;M>${Z
Jw%nK*mYU4dtNvj?NFjmto86xI}fv97a?DTb6grx7I8KsQJj8o%}w9_o&}&7nUEs~+ESPe{VFo{MMb=$iSS&9>@@umKrLK;>4$CVx)$htb!)7Kn|-K$<O<;O
%$8iIt$C$#^8;6%Wl+!$UIZCjX)LyINr9a)Th#WI>KA|ARv9A;Hl@413i(s&Mm|`ZCnptA#9&UGFwjB`$e?wZ;;>SPBcLmhXqnDn%6_eztil^z5U3uE&x&+n
T1#18MnfTFaJ@VMY)HMPZ`JLpZWQU;ry!!t`a;jYM{f1tzxQ@(f3b18aLyi+fqbr7l7hGW{$2JPQA2Ql4+G`5@x=4J24f+X&VjrGH{iA9N9qq~bczjjXt{<F
PD|KP=uZ@|%CQpnMk`ri2vN@A0qD&Id=p^Pv{Ss)o{fko0lgA1<=<|at(SBxH%B+`rO9sQ{YQYT$}<L@bSQ1wwf2hfYh<~ccDC{(XPK1f-(&PxeZXv<?2rx0
MZkVKDbS;{zs)i9`tX*2^@OLX#a#ehsk@D>qt-%`j|Od<<j||;-P-n^P|ef3k{hhLbrFFmkOl`_n*O{2)1X+J4#;^BYAN6o`j&;_By{pDnTrw=C%HEdRo%T`
RNif}ei-{f^iZ$n=a?3{=^1Xem1pp2p$iZ_18vPBepS5bLJ8upT*0hYR1mzB&{drkf}YZ4wwGpw1MewyV|{!7>)M>NKwx9wYt2*?QcEL*{5HC)A3Oq1-0FyA
dd6^!UJ@ZRhYkyB$%v~JHBuOn(Ld|#Ai(h;AD!ndy+S9{dQNC6<?`YW%xvI!{?IeOnwviXd=zejGOpfb_T<I?G#tKt9M@xb9o+(k;T_wy)7Z9cw6UGWXd2sW
Y&5oQ+fEug`C{|zeg3}B{cqOHHS0s*a?hIW6JNzwWT%jf@tb-lqOb)CE=5QfhPfJ#*1LGhKZ`wK;Lp?oeY5GYAP%maXMg;@HOaT;<`ah7(O>nP)%r1+Jd3RD
h6}f+Im3I&IYQvnFw|BV`q(c}==oVS0|z8r9m2S?@YF)!&<!%MmQg|i!7m5A!*<Y^xe=7>o^+&6WXCy&3i=Oi1&vX6eBbiHXY!bXYH(!M=pxx-jQ;qj{N2B6
k!pvaOSN5#C<HUl3>lgtCY2!&>@BZ!q3R_&`|j*iSgEPM=6{&4R~OzW7~R`NpF+l&vPUHwlH?@pDge%?!AU1o`&U+Qa!XH>EE#15S(SajZnsR1L^!te`vodE
jb~3@;t#>}ugRKq^Q$}(CLJE3kk9kw$2$SMobptnzZcNn6bTYK(uG<vq3G4xXmx4$f4Hz8C5L1JvQh!Msr~j%McOtBBId%G)5BY)34^v*V08Eb_}QMr|20c>
nox4`QApVFhK_xO+elGFGw@s-jWf5Cl%9Fh(FQt5jqO(uajRqgk~3I`-+QBpQFHi?+X=>MUT&(7W-CQ4AL{gLtmj9p6SOgDz=*?w`5Td3P>b>~H~D1(Ms!f*
I>3N%!E)AY<2t#gqJY2D>^DEy>e{uTA7&aD#;yC<N#iNZf4Nj1+DS1B0114m#Bj-6#^HD9yy|{a%>LDM+B4jB2CM!oQ%j`7;P!639BkcQCa!WB6?aWGA_u=P
%jbxXo@Gkell!rpK<Y14#y$^j0gW=-<eIG`&aFetFh4&d!pfs*GJ+cv(oQJVg-%~f@UIr3X^9;(mSK!>d@R$$8uEj7$>}^cKKJ^Nz{$;9o`07;cgFN~l$Sag
9vqD4L!8*=qDx)mzUV2M6`J}G*T_cw<rn=Z^~!u=3pe?p1lp##Wx)vz&Ts_YoZoj#gs(i|vcD-@EtstvqP1u25hHf$c5qvkv##Y>&Yqp6q@at0{NZXwyZsM}
^UOBo*>W>~5j(b`R!b=mdEGr-@Hyu2DET*jqUM|Iqp4mbXO|Gp`hLd=!2#3NiIIkd(o$9Yt}Y^NAFC@_U=WYZ33dg`cej+n;Bs0B<~Sv`xLFZ?3?;qgds*-!
$OFF)aHM1Di7@O`FHas6xDI6r<~DuGr!D+X&YkSk2_h5jvBFN#mQN-BR*&rCNUhei#k`kDm|HGxr*-L0%wK<7eT(_bu5dT8$C+aVG4FK>n38JHAnOX(9b<PX
1e*0Re%sD@WfYI948eXHO)9_qydFw3)&j6#2%>jf-@=_dJTZI9wXJig_1!2{lDRx>3g^i^4d-S0Yb`N4>Q?R}N)idSB+OJ}a)&QHE(vbmnOEXo1!W81{}fr)
$YvWcoGb43P@b#X<2<>X54tz2lDyxHpwTp^f7_Zmn4$kMLWa`jbn-<G!BO;wuL9l8nl;!?0E`S?cxLgC?X2HD(2L3DZe60)PXmwtv#YS^{rNoxm#f>X<XbU1
0;>a!j^@n(9XN3&+4zd8^HVO*X~)X(f3>Q9%*>T?*-J~SjZdlG<+bDlt9z_Ae7oxNb@}q!hEN^(KKi@mH56z?0hZa7_n+Vfk|;EcE<Mncea&uldrzxByBN-`
&jTCmH5P2i+q@j4F<u^uo5v5pd{e#|(r6VwjMV}@WMHr7=k~iFv?BDi@LBzR^aUw>EV(MM5_NSZm-_VWvGnU6oocw%FNsGiOnQ1uqHlv%aKv8o!#Z;X8GScZ
#;uP_EY5BYya>e-pSB6RF*XzXr>HS)iJjvHk(Okx)TH7Z*?!&3z!GSBf0n|GQJK>?`26Xyi8LV0YvZucMsBn<Amol0`MJPO*<UUIkEk#;^36M@b;V|Z%KJ)`
@mj+oQXap@-m1Oo1Nvx?J<2Etn!?#MT8WBYc8BLb-PD7(qz^<v-v5k?yTCggjCpqxm%!YmHK^Q5j=wGwbAFt`-Go-j_-Xni<gR{bBtRusI?oj{$Z=12vh60Y
kPoDdi(F)lt8@xT3Q!nVnA-LQ9pFTGyd>89*~2WohYPYQmK1M;qope&rVr;kFc7wM?eIb`J7NiKlnwQl2lpuOw|__B2dmT0o*wbwNRH}=ruo*fJ!JIr+bN#h
a6F)GcvL2?!XxpEq<@r$e7v1lunofE6FuA<R%&8VxBW$-6S~EBHE3IENZDhyX=oVC8kP4KZy%CR8Fxokrq12x5`Q4YCS-YKK@%_JRz63piSnUqGi^4W_H(I&
Vh5PUNA@?EWIgxOYAKSyG9}*{Sz2g~5JZeQlIHz2r&I{?L7X<ERK$CSmIDzi+j*7PsVc9ifduNETz>f8G18p~b4y5PbJ3sz)CR3!w{xklp}?l-Q^mEFjL)19
ZpfZIeTH~bc%F-s_}k-%3d!HG`K>Ev!|e(VKhqZvhaiGhOXDQH&Jkp4m2%NS3o=a10^%;45Up~1tci}>b@#yGR~O!_33gZNG`?EbXpE|>gpL@Q4Z^Ff{c_`p
&s{XDwRqZcIyI*4qtVxd(nic-Ma@%mHnC({F^~s3l(A8D?--vK9LLS01A4|u*4sjbAnJ9KB3d%tP)e=+|CpsPQWrqlN~5C`BsuAJ=Y0=LbHDK{*c<NE$@6CW
mC{T~;z%0uWI{Ks{;`dGCd$#yj_B?8eU6~~;NP#ce+7w*UVMa4!sl-7=jBbLq@De!RM<g{#G0#NBVf*pKQFMoaH17X{;73`PVx!R^vnmEa`(+#lMRl18zY(>
DyU3hnvPf}6$|Ysw>PlS_{MunH7V`i;rLIKG>AJ{!1wpTZ{3%^i3zf1A;{A@leQ3hQPXS|;c<jtm8lBUq$K|K{O!IFeg*mVyQ5!tsVyhhm+m#g<lK^JJBi~t
LCX1_>_S3lJ<!^MP%m$x75A)U`gF_wF3uym`t_GkTs2$}d!?1lknDo!?<laJg*5Low8J;x<Yukf@ETgRQcjvh=P=m}VBHYlg4efS)DrXI@J`2$vw?YA;PPrK
llK4c5^BXNXLKa~zHdY^vk^DOdoMNQqoq}!pJ?AeOISoT<sI{gcfo0>s211!gKXbKv<58n{a1pmQ}XA5bX%&xV?<Jj&YA4w%ASD_44VD&;IpxmRVL$Fy6}s>
Nj=#z0tLAX?B~9{2y{oy!$Zy%a^Y|A$(vTyOR>R5^&*KR;SO(pNHNId10)(z?CnIK<=yde1DUY4s5$le0BK@&K0z?TNfgvW2CLnG%2pxv?syJ?p}3X&F6WR8
eZUxEh(P^r)%n8Nw&53;M>nfho!s>&Tor!{>`$Ac6sqTLxLmvqqf{J@NGGzTzLEM+I!LIWFG08Yhtn|d){^V$m)9@+r<@64vQdt*acj<S#4@7H#smhc4Hom^
S?YoiHnU+(1`2}WT>Kf<GUXPgU@L63s~x5s!JE|3V|R5l1&X9m*DOTIsv$qhsaUP0)jd+$x7*gHPZLq+x*+tg<j@LxBD)}-KcTY$UglLB^Tn94Ug7?2`c;kI
x}sIsW||c^ihD{9(sHxQ&nVaU$<cN9)|ZLD7^FJD$)ywi`VXkUtE}dV2=FLJs2&M^DYaSu2Z?T7r*Xc_yt|ZzSnV6COSmJuyM*#S(k5X3atSd31?9+}tphoE
)RGi_?UG-=!fn@w3I{_9&`BM2EM{0NPNWNRIJh0i$&~xZ6Ppn~;RkQ4cIgoz1%MYM=THkaK$7yWjMRM(1PA!u#ieZa33v$XEmbCT|Hv$UJ#~NUMgK${O5lsQ
U=ig-d`dr`5w{)8gdiIhJG^rw>JZ6*l_&jNl*zaJl>?IlD~5b4+*)TZ<j#le&A!YynQG5|MjCJ1a{s<LSzxkp=@G63SBYQHMXUxUB|u2>8}(7jR$z{TFfQ1^
^m9J=Q!$VD5Ppl?ZZT5cL;Mzh36iArxzMCAmJNr5>Ri~^79SvUDDWK*?>~Y3m!7NvqlT2tlg{kb53x~wfV~v@n>~CVgn78+y5`>yMC?$<2Jhz8U+RR}x;JQA
8B0f4W%iju;00>@;LJ4CXWW+(K~<^X!5sHR2-Dmi2BCpxIzL4s2csfGuLZ|UGy=QJ%6b&Hnp{fg((Gy+8jfI=6P3X`k?UJpT|LK9_dY_L<={^YiEy?ECh8c_
?!gJnbJxFQQoj|ntFMRRKCWD)!tz#_liV?G5y6Krp@I!!c7S(~3kt?8KzOU`YVqa3^@KHDX@|lmI)a@YWtwZc|6AHyCTYuSx)5r*dr=Qlg63V<xX^GAvwQF&
=ng0d#MEca)vz-2|F@cEt{9}8(cJ+qlBIzfL~xz*1U1W^CweM^Q%&UtpV?Mp`7{e5BI$5j{%orBs9g%%1(r0MCVq#0RegLwj`?vP%u@@vv$;IdJ9-{}jYujD
V~ET_aWPC|SEwcm0Ygr(pDIJ|L06EPT0^W(FYc1^SkR|61B1(ZN<dc~N(h=fy;ayls$hJFe%xD@ho4-L{FN2jZvs|=9$&NaEHKz%dOwQvo;TC`nn`@s0U2E>
B-QtxC5Ts#b5$Ji7QU4vRkF`@1h9G0Sc!39)?NP;y0vAgU>cAOM;p8hUbytOX^F-^OdJvEm_F~59x0XSAsT+Zsjw|fH5khFCL+iTHiSILv0QSSy9{6t{KKS4
G=`NX!4|FpyQJMjd851ew{*d`V>1UFPtxNuD~J_=!_3<K;i}gHAlB~Cd~|Pmoj288iEZ_87XyQRPtW|{VJ)e9DOWPXjQVS^-D!6?KX}uA5V4v>P%L<Q#3=_@
iQLZHrk^ey3Fg!|ZQqILEsdnf2!X5nxjVRaz1vNc90`Vz7IV~T@W1~Y+9AJ5&Xq0{L&1zqiLMyV5H{84BQj;8q2iVxo76CKXOM@n5n@;Ffw}lrINrBA83k^?
w(09#ryqw3LCY38u(9kz5Z|Dhk9E-&ys%+s?PeQP=q=Sknd_#bn3YL0>3>ZoKGDkDO1Rp9rxol+pbP9C`oAqUi&63i*f{pigNM*dD!JKM|M3`q-6s&1QP2~K
(5B^o9ctetL1K$dc;zIDVb|wta^Jn@)8wfhmv;MJBWxlFu9q|Pdcc{dCeg`C8|hl-pe~@_b+XIBd;g<qY&+!RV*E)6Z(Ou>eW)8NYp2Z}`v~rp)H|2O=zyv|
QxGP#&uXo-xh<lbVVmu*cm#)Yytv=D`Q!hB_y6cYw#>IIA8JbaUPd0e5<v_swA7<(dN|if__fWP(jgA;Arno2+pqVdn;;F}hM!{B{$=m6f?K^ouUaV-8j_K*
!F>yFL1w9M75)~K?^d42BEBk(t&Gq{tIf+FLa*??H(wt_BF2y|hNZ{ZaXnCu0+#Aw1JlyVmtzpuA6+2r{Io<D7T_N@HkB$?c^vajBF;Z6dW6{pMi~}HG~eu2
+jJi%te5%3Bp+@bPYNj}u+jIq;lrI{rfnmtKzOP>sej>iEdD1n>tnoHIIq2oCCOB*rQ>h=1K(N#4kP7q%zI<;VIVpc^bRd)(6^woVVh-~>PC%DIN<4$^Gl6L
i2aOP(+S+W6D;qf&R!7168ZyiY7gs4b@ZV%7u}|r8P2cZ|J}~eRl^OT$WI?*mF6k$Ns?d<MR{XE#vQ|M=3vn+mfhcBGRmJVO5VD-3jw>8E|>z)#(Cbsl0s6{
fw4T|W>C74@bhd#>n3Wxr(Cb2#4h-bYvA_hek6N9r$eF+g4n*6n#Gt`MWtXeK}<-6%EQM~kW&a-!QCE5|B(Y6SD5s|{SfI8=2~gl8fOXi=D?Ww`$tXh`x|||
tNbRuPdxbO_~C?PJ9q&#>C@56sg7DD`FVvtew;m>MNks9L%8de@z1mOCpF`rRu*ndUGHxq@1?=leOQX_HwWN2kMZjr1>t3@-y<3Bn-VK4c<}F6M&SAJaM{zi
#+i-ZqP4^ieF>9|h&7<_`_?Pd$IqpSADVrGFStU{IYOxgpjzW-=CTc`D)Ng_%1z%=6xPMk|KLz>h7_tMmT_Ta9T>yC(FnJ=nXwb%)U?8m!o}V5GlbNuZ^*#7
cf#ctTYGYoCiCtfP|e*khkBuhc2@oxfQ|?dxyQOrD>Pe(jy(S|v>g-nxauMv9^BusYUW(fHTEl3f#BBxZ;_)WD2~>$!6Gmo149B+C%2i~y&f@I9d~GnvAz;F
-)-RgAdyEl#1|1^{!Qv}GK=n;Yv*UzEz}+qbV4s>bcz3)r|Dm|)X^-X#q7q*=q7_GErqt4j)j@Ek`(Sj#x?b7rBKF>w1SB})05?e{1)__Q8z-r#oY6CYU$Sm
^lIw3u3Dv^UG=JTnp%4Rqa_LMQAkY;QgHD4%^J<wh7Fy}G&h6V`q~k^s2~7IzZiR000Q}%Drc;@M^a!}z*FwqrWKMAZAuzpkKkcHu2hkA5{n^@i{D>ndNf?w
#N{8MqWDnDEY(Q!$E53p|GMB0-3ZK!h3VZ(%8<W@`IDqn89Q}1QoH0t6iK>uyS&?oVDH{b4Lvf7;LfRg8$bTDo04h_n+lH@T&0ofK>CpgP4HHa_uck_K$4h-
MB|!pRO}O%?0eQ<tR9QJFr(uaQX<HlIf?|KoE?vOriGPvn~uhuM$3<&E*uVfjY-lTg=QT-c0RAV4%VVo?{Xmn8ovuyXjs`t^}?ug^dYw5X;l7eySkE_|LkhB
OjAU8s_Od!mm~OY5@IzXmH7Lbqb!>hrU}&X!@ebAt_||b{JG7`$!!vFZCQX;T9z#A=|kM^=RNkKyy_5aam!Q->FR_^h7H;&t%YbV#rdPt@I3c7D!t@(ESlhB
=3OX<as5AqHNaav;gl*?L}q7X3RmLvvJ%9`!x6RSGuEjf)IT~@-w6gYJ38f;&bK5b$vy+^N66uAQl#+=rMzma#G7s9hy>`KFb6YX?Z6z~+ujEQO)0?m%BvyF
wg3!@`Zawo^uC(nNk}dEy!O|O_eFlgY8Qje2yzAdtlp1Jz^WoqG+~FSB|Rjzm~1p6IN4KO+H=UaqH%t4u}Z4ne?@6tQKl6x`KI}W>ng)(P@|vwi(S3;47xwu
)rX@na`pR{IM7&R#o9P2Xs|T8)M&H9(fm7DcUR|xi3gVGhcj(yoBm>_T<gfFoas)}MqfeH3jJ~BPZndKoT)jKH#gEEno88drf2xVhE|9|oc9z4GyTH~!4w|U
Q_vOiZTY_e-=b1Af=;@Of}mH_KM9Ir+{Z|X6h05lCC71OR<k+IHmwBIPh36$Y(A|3FkBHqqST83c!`Ob?}(v79I;BJ-!z~6)*_FC<d%s)ex29eh`9tsE731`
HEz8!6hcHt-Kz98tJd)diAU`-{1F1zrNR4ayiCvdt9dKhB46EK`%H1jse19}(hN*3p*FKw&-nyK0xRWC42;H%xC&Uv9*cyIk=wBh$}_$`S39~DQFik0YESu5
^*T?<Zm=w4K@n&n{!0;lsGJ)YEt`<mxtpa-lAxPVj>*6b$jVu|xD1KoD!X?c0q8pJ)9BNIfJ$!kzsFop<$_F23jT+7HUd6LwhGD2*=gr7Xp-Ji`wkdh5Ze?^
FBZ0FzkdnIlDu-DT?%lAHI3@{&WDlVR0@(|`~N&~S;!zmCqwY8kXkOZaQ=^_+IKo(-f<{7V_;7C>HT4$I@sDQd+)~>rCgZ+<Fw69Em}usGuU-&PeS%LLM#$B
BS*Psab6PjyH0`In3Cm1!vAm;9hqW@Rb36TY_|wosIP5Kj290^`Q|;7^^SX`PUBF|wIleE>C2o4R00vPvW7!Ze`6%27dwgY)SL<BNcXw?fWBd?+0Sx`kNnb}
O)DJfgs3v)k_^M%dcN-^_5O0-r{Qi}|C3?R>gMIBAVucKafG)qa!~=LK(^0|LiHcj{r27{@_}8GCTx})S$j6~@!*`bFl7ge17*A5efvhflnRFE;sZ<6P?Yl)
mI3uyNYn_NiFj{yN$bCdYv&}xHsdoM$6~q%ey9fL(@6mNwoEKEN7^v2K}#X5&eNBxvWnOO><+cLVDF{Wz#?yXO3w=N+gmKEYu(Kjdbr@2uuqysJL!VcMDCcI
l)b5Ivi4x#s|Lh--c7lcLxLk+c@KpB`fh;{732Ewu~ik^H{qrvWtMvsj#|V2;+})L@rh!;5wYe)=TEk%Y4Q5#vpf|KFX&8?#jz-HcTZ3$wbfBB>VTawC2Yzm
uD|{ajQ9EjrSdgb-w{+cjKACo$A0r3&4d=8l?Kt&jn8oDrlIkJYqBh}Uo}$w3mIRmVe2W-2-5v1bznDfT5j-V*IHTyT-=XhJ0S?Mi_L2Q0>dc}qeV7{U;THF
U}y|8^_NC|krYJi-_^wr%IBd&TlBn=7BaDe7?ZR-tGWhNbv_(x4$NLd<o9+%U$N9s4AoO5YJ}3$o>JK216pj!UvPg96nAM^UHaWPEsEsU)WrcULI5yqubttH
xJ8<c_NTRfcb#C8#0;<3nd50V$rI3}BNr<LFLc~r6`^*~<V#y8M)Xx^&8{qd)`sP$lgZ&vL)(#rqbPX#93>v2Lmpi+O`Rf+YMz;Hi%4bxb;?&e)z7oB_$*b#
M-E`jNsKQOIxLgBWU+2fr8Ol&d>emJCx1SClPq}5){n5Q>VP(?>HjqAbIDcC8o%=m5pGQi+}kLzWVd#0x~>Z?j8<EtC{Yx1nAF79axWNSI~G$rurq5I_9tJf
>0}ro4c>PU@pF5;f|xNxZl<D7z(O+;4Fr3B?lyS23u8{+E0O8)d}QMOiey2}{|sgifO*`a4MnwR0|*j$iE6`d>ivBqGq9$$Mf`i-sVv3f%cnzG`G-L(z35!l
S@Z_pql*rgsai;^G8S{ki<5r$lV}Gn0x+H|z`NmJdu7OsQ$vOvolyf<9rY$kFHUesDGL4xXV$~Nj$sm~7~h^%P!XCH_)|+4YRaT!V;P~GR&7_io)7goEuUN>
Oo$ni&2DiLYD%ib2EilixsU&CVHWcW8~U7l+P|Z=OQwt?PTM1|MT132@Sm8uE)vg}0CeFekr$Kkg{5$zXU<yY?N@r9DkN@Nk&$v{;${f*{Tv-K_bMlo2On74
+3`nqzI=RWimL`s#^nmJb|>WHy!|f)yQs#2$)@KJ%lEK_uNTA-$L5HULT){pMW3p@v5bZ49rPa4tb}$Q?K|rE!D<Vdt&u_w?$$QuEe-V+fN6T1lftH-U6R1y
pH}!G{uz9&@{Gh2#E3}gWny_E@BbnxGI~(L#PfUrQG5aLO1|#XJy3s3e|W%GyR<O<9OcNa4A=gIjf%<(etvNL0n7bOjm(&7@Zsaghl&M}BWFLndwMVJmjHG#
z^;Q}bW?n}K#=aZs&4;ev;^n-N`yOBJONg1uHElYYPT0N)8STPN$6Q)Eoo2JI{JZv1n>j(f8QBfJ8+yeZ`18fg|AJ!v2x=*6|Q=4y2Mx!JSn#*GQ3@n6F*7u
G)BVP7WX^6QcWN!AiIr78S^V{f4|pVh}ILKFD=zk%TDExNwf=K<GUn7&o<2*3ph&486owcKGF4fEL}pi2|KL*RMn&~sX>a{#j)d#wbRB^_1`M(<k-I4uk8x*
1}n$vf*cZhZcQ=&k-?^jfkf};S7k^+NhM;#D4T>&6C3GiKsx=MM~oDEEQ(XZL#Iu@h{ZiPL|4m6z#1vJ7^(wYK_0REInX=aji>g|+@2mQp5BjewV~!A@u*>K
{c%CsF7aR`?si#yp(C!6B>ThCGffwNs0w8x@m;`z=2(I2lxxFz`T)Tg?w``QhV7!#A|>2N@1JltaS6>jWck-eOw{%>(M%!#r+HO1wNoc1&gF6Da8fFMcsR4m
ti~_YZ!wt0VVVKK9@gZ#H+?@Br)hsIas-<bGG3eJ6E$~i*wQ=vNzjA0rCw&d%Dbvg3pz&WM4qLUFXyoh<JJ1Ns}sqr`P@E9rD*n!v7CvBVxp?boH<N#vG=Ib
_1ki7)17bphq?DJ-`Z`q%jh{3x(=A*PC2r7B{pXbA=Bc@7Bq%8<FMpSEW7-}p1uvt99$g$)klKB{Yt+JD|`Dc=QTS`^MrUTOqXm{20u=>w%e<>Sc%4nyJY@Q
iI9_|bXur|7_}%pk=cV|97}bCH7{IR6~d~R%aex1r6*RGcTc}PI#~@@e+SsGPwXCRk)*XVyqHT^_n{P4#$b>AdOGiEUb<d_*L@d{Oyp4d8~5=AJsd@@;#-js
L7ZE6JiBv-fzWPO=P!2JuDU(6H%TuC1wNt`J2Qn=D$fR8G?n^a8Cj*idU!$W6JPaN&60D{!Iz;nz2+88QDpaW@S=}ILXZpPXU=^iX*9x%bu7BUIb}Z}QO24X
ewaLf<t+Lt!;=q$K|8J#(Mq~8ttB-*@o7@jI!t^njP@Lvmu>y&0AmSmQ4l;tJ$5$Xx;c{i2k(9;{J<!Nc6UBh)@o7Di&C7{m=T`i_#v+n((V3_FDX4(HW~$z
?m@O$z+X?lSD2MfQY&`UK~LELnv~d!^R*aUS4^zyi=2JbK6&9}D8Hf<^2h7x@1L0(apeH;67_0GbS~(*A3{*ZH<`0B9l!U7GufHHO8Ts3)L0!tygW>CcCah`
rz|<G!f&+=hA);jG?kH0T1GroHfQ`jWqll@6o(hm1>plb71DO17>Le31g&a^@_dd*eLmlUrX1assAYT4^bG9k;mtYla@nnqIV}fcwfnyaTpT-<%!6Gr;KjQk
uBN0qQ*tpe{yp2{;cU+dlOo(Wf43qEOKl6&3yZ9Y3s@gl5+43;R-v%T+_NY#lNsunq9B~A|DN^GB;JK;TWAE;scP$KT&4!gKC=d;svC?-3h30gToT4c+NWCO
JB&Db-5RfVP5f=F@?1xmAGsBY13ki8V2V}APa*dN6IS$|m#Y)h>^LeXURcL8=_7b`7Qr%H^x#Z7ycmQQkHgStnwqr_fLh7m3{*Ch3FcL6y2E(ug7o+Oxhb`t
;`VYKz*$yxF?4|F*roOy^3R@FTW>{gCQ82(`DG+tB3uLc2`>FLTma9Sp~$3~-D5)Ba#Ii@s8Y}bc?IcUwzG*UOxbQk6)?>BP4Z{F@a}X%ig=*=@YRoRzy8Rh
uTT?rMn1)#(|NWQ644AgmR1e83jOFLQz-LQaS9fV64*%nqASw9enm=_XcN$^%o$AjTwhksIZ3uQ!sxx}ggro>_ym7Bnpj6`buGG8A~ek84{<JDkH%pjb|KzO
bXr1F*sL6zW{^WMboD9pN34Y#VJj-4e}wFRiTW;c;X<88CG@@jw;q7$+3@Fon}W!I&Ir`t#cqK!=38iY9t1!aJOmW7K>zw*WW1w=V-!GFq-2d)=!bu-%$qt>
B|M-T0qmRLqE6KfnP}L!>mm}MI|_EemDb#%D(Nh2IK2xN(1U=LE^p@WODjp*7c6N79?%n|k2u8cPS)TgzUX-^j0EUGgg}n;bnnZVV!<GXy!%7}^hCqF6P<`<
l?{GDLK1ex!U1{_(IvB$lX>&BkvBRVg4GZJz0r7?Ws!yJM_^C9UqUC!NPu1>FvY_I+3A5SHcgrtBa3JhAc{&0rGz#d^l1>(^}U9M1N0$5Ugi%Jc}yHw6v}c?
tJ=W>C$Q^!L)^KSTTFxUrM9+r1mGl6P?Tf0^Y2uB<o;LuNGlR>5~ufoi5+cMmWdf}i_$AX0rVk*-wZzn1)zJd3#da@zA5d)0{W4`NJ7gE7V9h;SnW)=qrFk#
fg8-gNE~t516Qq~-+nGdiXH-RLk?f-w748PFAyd~3>c*tM+9zi`-j{EbQfsbm)kz0eM`E?z%BdF8H-T&;vIHGFM?#TG(0R|0J+$y+`(uX>|sF!QMjDD`VF|D
fVoGo7iho%8ZlaYF%dueAmD)`l-@tT*~+Lmy0yP6wLhYTC=q}oVu%5(5z!21yMrmof)34x0U~gumBDvMiv(Pqu$|HpCcr*4Apu7dA`~^z^gp3z^UmXJ%9jH4
D1ZS}Fgh~N&Vt;Ye`qXzam=TyAx5x(L6my3ny_P7di$}vJUzT6{tW>*z#uBvn+Y2JSsxi!{M6-PHB`$UJv?xQY<tqw`1YE*wxEbT5hc@q!Gr)@5r>Uu;d4B4
;g#3&Xa3vHG?YdJuEavdzcTeH*j)YQll!+O^xNE#fUA;3&JP^5gX+y?x9TRV$cN}|WZ>FjjJaVsC#zE;`p-(Q?WRZ!6&5gr>a6#=YOk>6AGP8<*Re^t!Zrh3
(ZFD<qNFL2WiZS3?D){Z_&p%A;ea!^Ut`jSs#Kwf5x^$a3})@7*%KZ(Lp2^gO$*@y;y*^bA;3okEmf@%fHRU!OXPaRn}5O?yFv+D;m-bzH6m~(=DzX5czh}%
Lux6O7(du6?(sna&XStNY1b6*cqj%}%{|R8qh=39$iO-M^~;esu<*^UxzS#4H(pO@dmjZbgbt=%Ve49h-;<2&Ae$+|IwZJhp9KpTM(YyWo!shGUf3;RVUzI1
Mu}olhXV|wgXP5+|5jf&OCb=IJT#>7d%(HFh6nBtK}T?*iwl$*p}Jm}p2y9%CJ`r~9VT5>ri?2BJ5v|CsVS-u8`W)W6al!SvXyC@NIUm*xg#HrxF?zF-K4f6
0(WvJw9O2fy)jRH=zjvSNse*!d%%}s7+uB#XGIN$e||<o0c^b{-(irxcpMqHr}ip8uXE9JWIDs+Vcrk23!GkFq5y_5!1%w*3Am?+pu+}50{R5MVT>ABC&B_o
&<lE%t7^%WdFG5L!^XJ1a`PhEdEo#f7+^|73kwUft>sBQ0}v?W&yTP5Fz28EUfO8&EqWD6-~PWKb~gNsldhjPCGfxiWiCUxgsCgpBs+*R#iH!arz=h2ga8ci
8|+B~R?y8%sjt6?xH&c=ZN*f8hin7`YxGF*Amtg&FH{4zY+&_RM^1-}9tjxe)nuVucbT2!d|>-@x?iKIM&i<lkbyz-%Zrc_M=RKi-F<Z6`?*;ZON<N&3NVzB
C#L;IspudfickL=X7V>J+cF*(7BGsTj*<K9U;=F{*+HJ2$Q@8*XcGrk4hs2|f6k>;WE+<?_JdwZ--1NJ6rCjC0Hc^-e4*0lTB}X18%GcZE2nHQaq=yCC!hkZ
|0#T|!l^g==7lA!cPwj9<)|Q?0uL;ZaV^Cr<#)GM*!!o^szH|FL(62HN(jIL+nAWMlqO;Zc{^@wl)xuPC@d$TfQ|?(sJZa6V2wn9R{A<;fx9u}COesvvAdu`
;vnqWSSS>7dV&<?_0kyI^dR3t(S-yo{Js!^;zEOZC=#JqdI7&`kp^EsYk|jk6w@Kn+Ftvlz5ScI*9x&yKUx4je*9r33b4#6_mBx=29b`>F5@$vv8~Xe(sS^u
zyiiFjpbQ{yOAYR)C^4sA@wuo8*JmoG1ft)3703#;2-$m`0z0o6;1RjOY7A7KU+A!7#5fk%u|rgb{w_e8m@edsm69IG9DZRG(0eYTm4g4tEe(*JlCEenYv~j
`}r7icUuZdkk;hVPZNbw)d0QJ!~pJG!)yg(cS21BV1mWc_Nx%>Jr#sk=^f&9K$-4Hy?%LxM+7G1T4KB0$j}nZ#t+rPoW2XyUr$MeuoIw!-<oKjg{Pjp4(t1*
Ey9W9$NGj9G@gtEOe|c8;yU7tynfJ7eCfaJ_!`T+Jy6GNk%8$4_EYDV_vK{T3Q<86p{Tn-kuU{Mq9O_~Wg+Wl%%?Iwc=gPB{WVzBvx+<W3A;@M3mC_e{OscQ
R&)=>+Wz=*Ej7WynsvZ>b;$%J@AO<_ocRd-;*ikA<Aw2b>jaPbs1*`8VA?`cILrGG6cxEf=gz(-!hMFWIx{h<048j(@F_`FMpe26gn3Qa;A9CW8c_^pVk;qd
U;}T-@%eA{(`RihXQA>U{BVj&&qKgVZVl8RhnG{<6uo~9skDwUFn`<Et+hwVhPLuX05(`F8m9GRo`B656jB2kzmpG_?EjuBsc8^_4Y_vS>(L*xIGi+{bt1>W
DIB1A@O|!T6V&h;EcHJ26^f?dTmFWuK(DNt6e85eFlQnG8$<C{f=d6@hw%JQFB3~qB7-*$uabUUQ)FOMEO*|Lw`wBhBZOOkl6x{Q>)5_}+&kq&0k%*koS8As
#@x3w!*Ry-TCY0cQB_mf3OHE61U4UJJn0|(_ye-rJ@TeQ!DT7}3j9kObYD<2t>YW>sWQCzVYPlEctfn+8mRjq+G6(%Y875gBn15HR#mVhu38da2uWtyykD}A
zu^EAIAByHqXw_JDab6u51Hy7eeV`~I1P6GBmj6&d<b}L5SNG$yS^n05ew~9CX;z?j^Rg$1w{yrU7MhS0Y1$%=*zC>DP$$qwX$aQQ9KF+V1%mZJxVYK6q~2G
wstThT9J{B$PBRfWcGj}Tw3Bpa#i(k#`t&(SHE7NtFP4WI@PxmQ$%1y70ISPI3Mtt*7&dxoVVfoA>JGe&k?MPiUf=V2C0S|glZ3M5YgsoS*eYSaX!0<g>|Y!
pvXjeagJJ_QK9pQKZSFxPJTj1HgJ_Q%ov0WjEbs>tJX^rilNe+XXmp`0Y;Z(f%N&F>T)Q+7*KoJd;5os`6=OC^r77(DrH4dFr>9V6$utFiNl3QP7lerb@k{M
n{ww)AZhT7r#El2g5w2>IvS=s2gMz@Vmei?j=es77Oc$gi=!KR|AAr(ytW-!vf5GfH2U0Y@Lb_eI8FS`F$uc`95B9^+aKooS|_kg;3_>DHcODG<rr$vfyo^J
BQ98$cPOh(hvCe^_;BhY=jZtcoPt)<I*NrAJg|b7=fM5$)qoDROdxxtP`(UIkCD6I4#t_d1yx8h0eF_L8cWDBKPt%SzLNrhs3VqA1lR5$1Ym^`h=||&KIX~%
fTJc8D?p}pj#`E>UeOdmfC#JzTggj44YN61hkg8!v4dt6mVq6*>kb~j+Cde=Qz+P5KY;h($kuS5K})fXS@hS{Z<CH?BP3uYnM<9L7j*PCfg<^Ni-sTkCAVe$
<BsC_85tQ^IRKsv5L(#mBV|sICC+;P2~GLdMJMDVunvK$Mh?sU9zAi8-(_6HiC&+vuZ*azp5BepMi2_HM)ch04%9EwIF=W!bfLOc#>DssZ8m4Xl~Tb1rf|9E
Q`~eJB`S0-&Bc#XQzMF>;_5`U>C~QMKvgG18=E4W>ca(bvoj*bF;UNi>sGx5JP-K|RR1vB5Ov~~VnU?dC@CVPyl9IR1P(9@wvyPv0qX^AX^wEopGSH;5vlC6
jjVLH?D>zb3_=6oGn&E!^Lnct@k2iU88dhe>C6F@AGI;oqeA{(4rL4v%;2VZf^93%#0x(C7eA)WLbQ$1N!Ez9=#b_2K^bB(QB;;}{JTNrfRiKqf>=Nt0G23}
QWe?W76F){DXS0HE!(~O%P9%uNoXTg+0T}DiQw_B%3eSjZq}U?!D%M_b+O3C4T4FeAN9HiM)Sw$lW;5|Fr(BYs>2Gtiwm<x;7Bw-2#%w+QGNMG&wM)5A^|h*
i={y&n%e5ss)udje>%R<)4Kb?bW;ecp%b9|Z8#vBQ@BqWYM*5h#qx3p=|2INq)(5B%RyIUU=}7We8c?G>2*#SrkQ1e3=<T5>$Q`S$9(=pg#yfGtc3Q>IuwG?
)nYC|2QTPBAGu|6&eq<p=l?)C=hq|a6=}m=RWLlvisInp$dG(eZUnzp0FN>(U>Z-TD#pQp@3x45uO4l{X~GS;Nr9%ZjroYBx&f3;78rzyoIL6Tb(6V}QxGrq
mNtqym8J@60tn%NIddryql5YVzDs&n2dO07XOWmDWW~mYt#2y=l<%+h1#(_yf5s!iD}I+&OKLIug+BHliw*e08!+R81;87tRy*HO(ee3xV-|7&XK4|&3P}`u
DZY1x2X=5>rQr?sMhRaPIzh2AQBK&1U?M_>g@B(q$XB2aQRh}65r2Ees@$F*Yx(<ESh$B?utF?!#hJS!0<c33zTxuPqmU0U?q_%ntA?iLiI>X7L;;%AOrJm<
4x-G`IDWyKsWF=C;m!4=nkJyf@9FQr@f|`iBCsRFOJ0!41z%u@C8B)0%q$=6kf_;>Vz>U~U5bqa>{webik!cbV2dN|4n6u+|Eo=+KtHF$_>b1ry$00Do<_WW
br|qSIaKeD^BokUbG&MK-{@SEwKOOp13O2*AmN(~!d_{kT0gN$hRpMAT3|pu`g@s5&ONBBHeoWS<e~ImrFPyhaO3@PB4pk}!EjYu-SWyu0e0W0*;eiHURNk-
g&dVnk%<WBf=|-FF-(d}!*sBK8GM$FjJKDMWnxl?i`x#U5@s%>+@!v)4T#^gvEiUD@BY)PKlXS%)6#3*%X~vEYSR6R^xISJ6bJ7asJrqQPF>=hQT`XEs0|a?
s_~|uXbn~!x`meYpE4Y<Hvj@i)i->qXc#02iJhRGA;rDSGNBl#ez(uJ0XqR0`ooh^H}Za^Db2NvNKNtD@LXQ@{!da<k8N}scn~PoyV$ZTk*@x{OWPe(lJk8X
41oQ|@3Miyx|9I|;9;;UIt!DVu?<95YOrej`Gkp4mI-Q-^m<*g=m<anv8^Nsn@KWPeip%%wp9D7n!fiR=W+Q;1`2FOEC@iI)!ucLr!Uyb-Vku3PkjZ%EHtpV
v4sQ5Jf2YyfdCFZF9LGT*|nre%c$DVxSkwkP0VPGrW0%FBPj(0kVbY7Qpzk!3aj`B08zHCN~7y|6iW>Q<nmFu<VZk(1vs)7oxJQ!)^CXuOPjSUk_-u8%{5F=
ntf4h1ObxE^AoEdGfL9z+F8V&?#NUVFMK#luYdpL<t@u20|846DO9sk!cKbjw+BNvWZBZE9cr7zq~xXB1;<kmkS*X(=Tzb{T!R+OOKw@KOV&5_;FZw!@O5m}
j6nechsr-{`Qy}kEwRcP-pMMym~Ye6>hW9?F}zDV1h9Zv0y;sZ{(=Z%x5})Zdd>6e-6Z4h2;wKbD6U};9<CrDd{VeZq0@hM`l;(u{hy7>s__ll{M(vCg4#&p
EC?9=Dlnl67Kt(bTVZ!sNk&mn%WEW>=f*=#m9EMH2LuTj0HJg%&)Me}MKb2BGKsK!;>ITE55sRogNunEupxHW-HnRyl_x$ZT2gg#lmFm(%fT+<l79Oj0{kG%
5`xJwBL>Jh`#W95J|5CO6l#BTp?arYV--^7Qnp*bgTytiOV`O+;G#^5xlGqc%bd@D?5-?O40(RBnik6-0e-6Zn}Vr%kC|nVW%~CE%`1`h8YDr<$#Ogvmz^8}
P(bSIr390Xdz>HsCX+0cF|f3i60#CK&t8Oh!FlQj3FycpfwsA|u1G<WQFyz@D4z)YUlFIgBmMjWA&er3Kmj+VJtZw&Pu0!xr0+Vck!KCY_~EZQV~dlMrp4C}
63Bni2;!KeHPVgorEWBxoncFaWCM+N&^qbBIpt-MfC6jvgdP!^LS4_%Wb#^70fTV#@7xpmX^{JKNnYF%NRVb6j}%Zp;YxBSA^w8EexF0|m|1H_dXa%ug5$76
1`3wAp8}*^;=`H+)K&y9Iqh*CDo6EFvC#XfDEvP^K|)5AkcDi=K*c9kbyRJ<(ug=mnWAjtSY{jNI?D!l=b9z7^~~i-dGor7;kNiI?*E7Op`U8n+wfO<1)CKv
D+w%Mj_}(hEo*V2G=&8^YfM8+$8Rb0BlIa*(JuK$Z`olNkl^PH@~iba*XmJI;mwu!Ue5TJ+K*`gsR1v{hbe9XBz`O;Jc5NCibm94e80{*4-}u;YFU+MdhH=!
MlYv^1ByUE&0KA5jcuYnlEfKu%|Db2_y2m8%TD6Pc1$=zK%&>Alo9+DisPvcrxu_)tR=KR-*-(LK60^hGN^D26hvTzY$k#BVXSbHF!<TkmX7*I6Qzc<3%Aif
pGGUu72!eTZ|jB!L~aVN!zC(Jf@KCOGCxs3sM~niU)`SRl4cMAx0xMFd5S<qv)QlS?7mVAKc%Ie;*71RgC$7zWTHd>5{P(0n8t}Hm1o(M1a1-SVwn(LPTHz&
+ob^|ANA2>5P=fH%tpJE$Rlb<kYKbFF0AkSqlPH$S1l?SP*$0RfCwZo%{G8g*e!`POxFDyIohr!G@o*D*wB?VsMxjAsSprBQ1@rE{?5ez!6PQ)K+VsJQh=V#
cgsG{nX(x;7z~L7B&hi@z7ikJNbhpre=QO3{!vgr8aCPI;`NrC;vhK=0})&!Q=VC^{~nfg(!eb2_|EP#NJwl8&3(ZC`=Lxvii!**6m1g_&xC^p96Tddv$mO4
99x%+?HQ_&eNra1h&tII!XZ)lcOTL;08$u3EFdriu&^-9plP8ms!1$f0O(~#0TKl_cCWo;<tn$;)sGVqh{;zhJam^nz5}?qYuHHt5fE`Gh4{KhPb-S^;<Kxd
`AopAY$GLj<nAl<8{0WFV}k|E6Vdc75*LLH9-nSvR=m`XqN<?pa5}ftn_u|^z=s_Mfe62iRLP-EVdP3RL=olbHAZ!!wp$UE;J*mZ;ss^hRS@}}O10VSS*Ud9
?XpTmik$>$ha^=3cHecd(8N8o!wd%`zF<vddP*?1dTLNVUMm3#d3f<SMk$2-oU9pkXK|4r(xSp<#9u^0-(;nx%1IRH>t*R@q1iK^Btoph*AsXGB*b9wQd8$F
;k`_g&PK)ON$Ms@O#>}I0=Fa&Xcd<WS7hNqCa`&H907H@D@{4HT!DQmM=U|ZZYs$~!zU@}QoFnwWWZVaAsk6^ly^s5PftYZ*%YlJ@%o6@IQYRUj1R`~aS(t8
g5j-#S}pRkT@r3r=<gCSscA@Cf7|G8WYKGWU87_W$UvqoMGq`{Way4$Hdzy7c+3|1haVtm-M#kR(6!ym-+>Ht39}J3*)_Nj{=lZKi@^){*<i~#y0m_jPc{6L
f}$lN(7<JDOBZrvh+Q+LndXYO`x&S5kN923UrSlm_?<x6Z-Wfdfl3k-FC2t1t`srx54L#~{&Es}zzWLxN0W_~?yN2n&|t#XT5mWY8OP0a<8-Q3hOwkI>0+zb
<x#Is#845WZh{QqNtP6C9HYkl@ezxe(|EB~rgG62m7^nX4thYy@u@K~(9r&^A%GA;W7G_oQ!cl7yqvc~GoBn8u0XUJ7x|5RaSk&4kCNY&?*CM}GU#Tag9n_e
k(a>BL1U7r2v4(aos4>-0L^#4b6LQ*!mU}^_TR2rtiuS5IvtfnEl}17Z_-3u>M*c?1!Ce)ie|lLjqeU=kuz!qsfOzszfTUYKYz@sjO(D?uc(6zgCCp_9A9*4
DBAKIZfR)2lZU+Q@eA(o!FT(H&qkQPAS1l3Erb8>_eShcs14hgb<`w_7@%-w`qS~~%DFZA<sM{oW6xG1T~Cw$R7aHrSgDkRS1_FOF7iN*6okBm2M@}^0ZkD1
J{IfxTnc{-liLz;n*o1BtmE=dR6iJ+{SE$K|9p_?m=3MW>lh{dqWddP_tr8SjAf<F)cPYXgUQDGWn1zcXh^^i+wGn#NuBq!z@7BYNb>>#gI}^=DtJP0kP!Be
oD4efAmk5Ch;g5mK+hLcPbavvJJm&75GGy8!M2zG*$L*R(g8x?loh}`NaJ<wZdic`t=Vz$xKQBan7!9S53>w)AN~Xh0uVtU|J#0RXT$7WCx>nn8-$u{E!{`A
l(bGpMRD19>~0GKAxOPx5uE48Ykwx|5n&0&_)V3q(AOULgg3|Qk>%nTt~(Hd<|Zuk&6*C!1ysyM65J2B+}0(|@2-V7k`TAFA=(?6AOaEWy0>T&=0SS)1yNS}
iK9p2L>v6<@W00z7f2Qx)ga9!5JF7j&E=6#Y*)RqaucK}oPpYb75zy$^1F4N#_8W01iJzf5TTv^bN)&m6|avt_}xleheNLl^^b$=`T-`%Ty?b<j&KBo@SL66
Yp&-UytrBcT}nQ$k&NClzJ`*dOL4wUy^>JOQpi9=Nin^L6xuC0^w~i?xH?X;$n$$tz=cUch?66vbul}B420OlZ)P2Z!s&3zAi?B?JfqxFcD&chg<ZUp)bg|K
e;TQx0Fg|Cp=Ue~!kC!szCUTRhMaqa3}p>XmMCnR{c$9Z>d-$BvUsz7T?^d0T%U&h$m4;7nQ0epg&pxyTtJJ7O>n$+;)Vq*l2E#lEbxJ!P5IP|X``C*OP8L;
N4tm|H~c4skTQSP?idI{?0@PzldiFyCJ9H1Y<FZf+Hz_Pr#^B5Z=%T*&5?_5XFy2i!Ut(Xds{UG#xADv9FOyhaxtIMavffKOYQV3Mj3$=4u~uv#A5+JTn`?;
TFp$F3I=Jd)-dGG22v2xeZ6qaDdwF)DB(8?y<dGWM$aIXg6Mc3(HeA2NrBEd1^e$uo!2W>oly{)V(EYiIFTr6bsN(>P`yT*^K0fu{)9%in(E5)bEs-3g$FE>
f{_`jNhuB-jwIAUpIA*F-WvD8{Bb*}NS=Rxb<aFHhWGxzN-cb)DB3Juou;Dr-siS?t=qh~a_2R&)R_B{{~Na3XdR@$g-|3S#sD4Fu~7OY-`yb{m1hn~%JMy@
pvrOgt(W*0`4NB$;#;z)U!<YKud<y*HG{{reEEl*+8>URo0P`*a|^f){&^q;=`d52i%V!vg_8usgx`Y!M=>dKBTH?w9+VRZxd%Y^fkgx=X#R%Y=Y9-B`k~-!
x#Pfx^v4Kp+zBtZi|<BXnaFmRhb|xm+sErozs)g$p+xGOnMA#rkjxhsUunYY%F}q9r=>KwxCc^*GBtyTlbh}bBYXl8qBRg)RY3s8vki!%{+E-yD1Ui#O(dW~
<2xdaidpyfk!tfSo6u&bMF~iM_zaUFEkfW*h_QQbngA(WDhLg(2B+3&`NR$%{^kZcO!9?<rvi(u=sPsYD_P1tNo1fRn=gSl3s_FL@d$O;eEgDS75+i^M>E}N
U^*D8>TQM;ZV;rHH8r-5Dm}+M`rYvrFeL=T<waGlpfTdnPoi0FVG;P{rBHxMjJKK0zWC7aE$Z>C@Y}inIC_D}^KXjvVygnCK^e`-(MgcfizlN@=4K@p3Unn-
lM?TFARls)=VuUMPjrFZCAW;3rH2J9k&<ern7N1z{Dfe#6_8DOG`U&G^ey*i-q~5$O(ke@FZ6N&DMpI#_8U0Z$PMgBGdw$tS=OF2GyfEylVu#ikUWUtI^DZK
O6Y@uRIUZyVkPrOyXDTioI6<UEn)4%dYyZ)fj^>})&d+HQ2m&{;M#XkT8P6}^Yous`@rGed)p;C?D)c-Mxf?l1r%$6l&5v!PLnEOXImxRXU%oxIZg6<%BN|h
ygI9D7m8ip4?sCcmAf1*m<VK?s(G(%6H}Ky9Zzxi47$PWB`FYcXVuDNJbr-Ge~QfiHL`by_==vA2RX_stV(99N~qQaCJ3mC%Qis5WNE+ymdL>5;JnTYYqQf!
d<5|v16E0v>=5%e2;ZPdW;7{8OWD3bSO1@l?{N(ie~<J}oz)M8$eyzL32Sk;c~G_##hVc!96M<y2af<`;6C11{c|b!El};2Bxw1pH`bp0k3wyG#3RW`q&KBA
b$-?$2H~c$?}h7iGcrs3SP(%{4`2FKG4imNzK#*cIvtB{5Y{#UVvv(6(1|0W!e_({2F+8=|M8B+a${Uz|H(MCOAoU$ZB{~KMFcYFl1qz6O>GXwfBQ#+3qtu~
*_~C|5f7P<)amqh=6{TRa??Q!j#u}{2LXkfloqdu;?JzeC<fB85fZBR$lbPn(=Y*7gclSNkRguDMR8eJ2Pnr`cr#?L9@hPj<9ZCpvyB2c9@mp?+qP}4mTlYC
YT0YcYuU>-mfcn@+cw|le!u_zAJ282bA6DaS>>6LQmnCi0b<9V?)Cr}`mb~O_L_W7;-*oDyD-BLn>X$h5@xb*ML8uPYPxs{xbS^|;rWNJF4qo(MhC7#(X|8!
b)=3ps?98_)nV@IY~-zV!R#2KfEoER<F`ABno|iQ67&yRbJIi{JQiq7%}>%!v~@$QT*a?1e*wlahTnBJmyHZ1%PuPz9qaqy)NIA+g~uI|7k5pdcCEDgKob?r
#D0|iLUwp4E@BExyFaA~{By%-R7-U^p2C3o9o;*Pg?!*Iz;p%fnO8fAtsxo>-dx>3JBlbMVg&AZaDf&XAo`ngxK94EfFS;mlMG2oW2i}>%_;e5=f;EP1wxK?
O>8j4)1L5nEU7XBT({i;#^A;lTTWWNX@(rn-5*YK8?MHdB*qiq52?)D8Tju78ylw`U;=^JUV@yXQv?;l)!=hsBHV@gotYO)jd(jXW~5h!b2<nH9?aBI&SB6+
20?#6RZ<nW-V2_iVEz`diZM@LXsV93$7OwEQ3IIM33jshX9e#y-LcvvS)PA4`pD?rU5t1QQb(h;T1s5Rytx4TUWkjl-+_Q{m0okOWat&?tApfJhIu5r{phom
(9^a9Rdxojne~iMvTu~mp$Ptv47(IWrmLJVMIxU!;I!e|p5fVNVAI7BApTH5k_9y=u{QWh(!n}=CY3<1S<&5=_R9Ac{#pnO70rnLEQ9&&e;23NH0~VhEL@+5
>Z8a&e*a8bYW6XY@o~83Wj3RpsC1kC9B@!%gomt9sDc|LdI}U{o>~s$l72;STl%aqFQ&~BWdtoJ&<covJNk~HU1uS^AJjK*u-m=2%#^_~PSg@TAbElK6|!X(
^UIGCz`;NeDb!jHnvIQ$ESlvRD4)QK97}eNSn&LoN*14jN@y1)0DmoiC}91wX~I1dVr8n$MQx9N^dW7LYkVHidt1XAp|CIw9?^UKVh=dDa0&17oF9KO+jKCN
Sd?9^CL@Zle`HFE!~ALUdL5L_rF)$L9D=;Yl7SChAe{v)|3*nh)G2?kvQps-E*#{)44cMiv$eQXL1eH)!3r36bgdP9CF%;*j8f4WDxMl<T>MURZt_P%WuUS1
{?)h?aF`NkA2*GsO!;Nj9++e{%tBc0iwKk|a+v0muXmRTYl{l~@KC^xK+|23gXENpThZ0<wr~5IE+9rY3MT#EzqHmOLn+?0j|I=MfTMi6FVvJcbi?Y63qe+R
BP^~sc~qyX<m^*6pGis#HbQK9fkFj4cAA8ro7%V3Se&UPgjuyi#y^~|>`tX8_g6?&D>#YGB23c*0Vj!l^g)!&JCiH_y9sRtE7yS>6LQuG1iPbJTpbl{hSu5q
_A}u0<4lxo@)&=bqpi7qae%KAWdI#3V8#+_sYQ?^d5YKAA3}(NApTO2a@%S$2H6J|m&>ONk#}kwG0&C%+}XfGXN1?n{9Z{y(E=R?IEGlXZy3A0niNoW7OpDI
XH?uJAqIn*T2%iMVh3)y>Q&PaeglsGX3XQdRB$rN`-R8V|5b^VUKp|iuDt~TT|#=Qzf<;G7bOZj*r}Yn*jzwESB~ZpJ9t=?bDYZ2z$QIoFZ)S^7fIFh<?mP-
Y6H&R<}UVgueB6mI&vqG>AyBsP?r~ZDyp)z0&G~Wk<8o+%J5IXrBDhk-}ap=ST*+$&Dp~2-{<#^e=>n!MCcvMM`I1E5*+ck0NhY@N_9*6c^=P{*5rl%LXjP+
GKn8w#kJDkZoQC1?J4>g7cm5gzm$+D@Pg*q%-Ve^#WP_6H!?&eD-MU9vynzTr04o+omBe#|0YxZhfX8Y_9G|NlbqgtLK2uGStgXFRF>BcOo-jb2DqP=H!+U$
_Wy@h$Uhf(<W6;y+Z}i)L*^!;Q|pz6gC*hNFg_4hyi3UBOx%hff+1AFB6qweO!2}Bd%wY<&0gc|uAdH$r<}rh1UvcOJEDEL@8)*^LZ?mKmep!6Qp0?ofBb$6
B^MSl;2zOWTY9_1+)x?i8JN)FeG5RC<*V#pV-;fS_<}nOGfNw7t~?GJhMk-lDwZ&bN&dm{<1ZthkihUmnuq(<OQ&kiGJQDu2{+Y{c8#*IkYtIL`ug@)8wr*p
tnA|^0D=xf+iF#r;!I+kps-PuZ25oa+8oUHq&s;ZRIq{)pcA>|FA0&s5D6V#Y~UZ(-~Ei+XWXUiG>p-CekumId7+T}xn(7vnAKyxi*Nv<eIm&J3LA@BHym15
oltktgq6=Ydmx>}D4JGOxunM7MwRt?20$Df{?raU(gm9zhpERObzGjv+0iI9-wM#jj&Q^r*y8$=(wV{k+h0oJ6@sYNYJ8%19UN6DdX68f?Qcbs#D#mFPwLVR
hxk7blZC%e0+3E`_-+#}OA==5E8)whWGx)Y4vW+ozHye{s4Iwh;~+TV{!fyqV8|2N@5TyezLqxS8PT4K!~s1OPAs&zG4q)<b52O#bZ=I7%(oqY^513e-|7+n
k{Qk#&vW!F;i(GQ>>@gT?V9V;-tn!bB$}E|Bm_Y$QsT{%3^;$DPsSdqKoxljCC-Rlm<6F8x(o3)$SG`CZ>=SovFZbmJSgBwcWn^zB~6i{W6bTUiI(774gs%P
7<jJFdyRPN_rH~91CW`{uyEJdpm2V<Rf$~Phm;ro)o~J+t?@Q$()RB~mJ$Z7C1?YHLMyEkf=Z<eda_R5XBeSnzXGFLw_$WwY#yL^`R;qUf|IrMso}x!<Fg(N
a=$jtB*R*D7UMs(X?fbl!9qp6N?Yqu)gF->(uV$82LL)*Lv243R7qRfYNGyJYo!xHuboUj4Cj#UVBlBkP%W0>-@$1DU|K3pX24ozCRT&bq;O1lGN)@EM-ohi
SZM4-Vxm~Jg2jGTCL{tF{yu<s@IL*F1Qnm0wJ77+@Uz(Y(WcUp3kBsv7WXed>Wk_pMO84Qf<zkUmBNJ`&6|~>ksl?-uedFb8`E`nf+}JeQCu%nTq2o?;LrPC
+G@4dZ0LDuZ0GAzgb2Ho;PtiH<qilD9QN7Wtdy!6sg`ZHUH&h39U!fglm^qi$jI7<db404JYv*CgOzec{^3zYp=kX6IBo!vK?F;vI4GKd&7CM|>yf|hk3onV
{pLQ0eK~)!#ddxt<?cT((P`Bn<Ny-d9y}2rL3Sy7YeI@1Edue&7|&{-H~K%aBw(X8)>|?q@u|n$0TL$NZ#&O>J9%;b%z^oo2IIEDJS2;2hpoj4L!ldT8lR*n
b1Op~2`oR*Vg~o#b78#7uysQrENnD(azd?9Q^>)FRQ2%foy>Xa&AZ6e0um&8m=^Owv2&sRol#ZvYbSFZ!Bq$*i*Bd_8T$VAcn8DzeoHw9GFT!a-~B6vNz@}O
MT>bKi%RBhbM=B>BHhBsr`mgwzG-wRi%^^O0wl_mrvaWt_;6$UE3=WvNwbw(g>=wlb6bkx<I@^kFpH`Kwd>p}ATj5O9#m1CGqbOrd8i@K3DD&Y0>U&MZcl7P
V5sg;ulxH^Sh{6Vz>*-Q^m-6VBxYirbs9~6cI5GQrb;7TazQ?<VYjuX*%9K3-9}XdASuH{_tuVI(ej%cXV^)K*W)3(a49adD9bIl&2Qe0yiRI2{C-iPf+cI9
0{6N&IRSx_2Sd>=_xjhljfp~oueffU?BUstBvL+MtCg$Y04eI{aLhorY<pkj_Gz$nXXQ(gCA6^Q_+lRy=7VSKy1lFl@hLSN2x5r}o9i}du*3wxt?Ag4d;tbU
&b<G+m6F0hOE0`0e#ZJSsn>Y|P707j8q|c8cO&0UOI509Y$Rgh@aoBxH(&qqW8fc?Y(`096nqi<5e7)=ncE){wbS%V$8nJcnMsF73aEjIRf__QhsAn2=A7OP
rM~jdeSqZfiK_e18gsIdIaFF7hx@F2Y%Xz#;2oD$T!5s(oXl$RXx~8%3lEl(+VJb9=>5j;Wh|4X-GioAHb-|xMu-_l5J^{uOqp26@xEFN@_^JGE&2#OQT^H0
F4Wd_$@y2UBo}SJZeSM~?PZFYUuXq6%5ok~A|So%O&2(bh;uIJM4_(oiw|MO)SD}o==ixB%#lMUT+dy7ivQjJ0c2i~o|7^94`H=E1D4-x`^?)=K_^$Kamlzz
sLkZi_hF~hsNBnB2w*wyju-TbM?}h8Qv2u{p91gk_dw^!*W@mkD}3|RNl{7VL5gYI0W7H@2^O;C_A;5tn+8|-8X-TW;(a@Lh1Z_{CC$CC)h*tHF9#(w^{?%J
>f^HLydXP;$&E&SH3w-?-@b6GVxWiR*3_)(t6061Jz3i~g@cF)(3`O&{?ndFcFd?gpR@Z39q`H*DA~*WdkcL4UJF`}>gSY#Rh%I}p)z5kWaQtnP?4UD8QLI%
Yh#mICE_JGcpbZ&X;O@b`v`}rHx=su3hk+mH^I<cqW(RzUawvV=hV><*W%4SR=3>WF||2sdHCrD)6fDQ2~1(WC#1g-UMAU=stuC79P>&I;W5gFu|-8P5H@s(
!luDUdY!NAngR3!K~cPz5Syh8o4`_!yR%{3csmqCPwb@zqbAga^aWb?h?H&3dKW-Jg!raXQ)p@g0ZU6Q)ekkk68E2-EE-2TNQjq~mzlXZOiKU$GABj`Q-nTj
=|MLx>zsp?_-F}dvb~kjdk=G%LSxGg>|Cg3ucbe+E}*a=fTGCQqv*&g<M-hN@j#sqT!xnNnP44r5O4TCfflKjx(31|<s+510E%&D8kG%&m$qQ2PjgAl$@T7a
jVj;uuTZX8YtQ;dMd+kM&s6h|9157?<F_{ja>GH~w)>)d4zLIyQz=rtU`fmxLz%4{fBZ}*wfl%!$XW+ba!D!z=RJfSD^W^DH1qrCZ`{AjEfoUpj*Z0S&ls%+
psuisrW{C6!ITL@auk1dHGliaIKop)ce<fZGU-O?;iD;$tQs_gRZPGTy4~`Rcz_D%N5+JZq@Q`D{i!|pi|B+{krVGLc`T1wb$yGzi!zFQT=rnR_6|^GNfjP(
({@~{KDP(|pYPdeJ_+%|#uF*Xi=FY%UFr$52P~W}xdI@FWorCHR<U~Z9+iB@Sd78B3pIh%IN{)JMKWv%GXe!&)|?3>uRw!6FMyIy6+!RDEsQ2u*+AAUpJjh~
z_-cEuZ&ZW;?_!=*po1C<3w<qZ2%}!!)tz(QadX%Qf+iK58}48Q(3Lmk>*rwj?sZ)Hgw~d!Gr3W(+xlc32ykpRKHTfUT28U9eQVTcc(#}RBU}31d&bqBeGqm
h22k9406MRsS55E&DTZo*uol0E12ooA@kH!7Y%0`J%>A70*%4<XD`2xOU#=-0JWy;ap#9`kMUb06J+X$T<*#!QWO&V5H(R7bByPQFhlMz645o)3D796Zg$f_
4m$bXM96Psql&p+Z3WBMtX{;j+Fm?g<<6kN?}cL~3<8+ek8&t*Y=2G+fD><@)KiVyPJSeWPf1^G<!_bxUNFeI@a+8(q^b<iQ{IeNJ|}{K&g{O(J%M^_mtMHZ
OEm+`fU1vqu5bf?tSbg2lApns@iGl0--$RCFHKqjZ&T3jfU;NR21U<|<rt?Sl^|2TKDKm4k)60WQpL{yHai7W3Tcek(@x2Z*D^ZAteUAmJv?a@e!F%I$A?IV
B2?t=+-T2<2)0n9b4YIwoFr?w6LN?lu?OK4_OGvd_bC)lv1eO+d?l-OJE&VW3ZMVC<6msI%zRq|3xCmEUyB4^^1)v72YahDUPfy|extj^f6PE>H_`kHSm>IG
1hy^hrFPUvuFd+WzU0`Ai<o{7DmguEu|0iWKg^vy6|N7NOh{l0vz+!;JRD0Q@gpQ3ZJ!CdOTLI&@L=ZhY8R4lT45P07>`R5lt%X%upi8;+Dn}%Fw$4KG3gqZ
9j{J~9!PWbon5Im=fvlE6ZMZDty0ZU*8mH$fosR1BT9pKpd9uHLPM~vA@2Xa+9vG;S%pSms@89H^ZL%AXCQzKwumU@g>F<~9@ZUAkDpF>otE^df)BR!&6*h?
$lN+syc2?zN48DLGXRScy`r@0Gl)(jDWohH_<jx*`=L~C(`Z-C<|t)rb=c(1=EvtrCWj}$ViMkM9)xMsKlS%i{ys@DT-nlRPb`_A+2713g@gnBI>&VL(N9!0
LIGQR!pom}ZdG(4o1dfjGcUeIjm0OoQgwed@~Uae-9X5%kk6Ujy7)H$Sh8pP%xy`UL*0F5;zReFqQ8-N5Ogkd?ot~qG*joMcZn0WdgEbaET~}1r~(!CV4`#~
N|U+y8n{_RV1#h4p7RP_6jDVN1jnHvv?zTNW5<>WSiVJTKCG%(uj3@Y>eCwox76ZP-wxY-;Vffz^!mLD;{H1VZReXr7!bri8jPZ5g6p@B7O(D`+WpFksl7Yc
IfjmA-k&3bNzVi|Pb?HI2YsP~gaM1^g*o=MA|4BKRH&snwWqdE>4BxcefU}AxQ|0ifZXS;dCNOt>dYIkWEh#_+Ff3vQqT9JBXi?vELz;XD`*A&Okt4B$)R&&
XB8z)^fia|fMq~@%^1$=I6W&O_1x3>=Eb|&qP`=dy<g=Ql!Xh?fpq1|%r5}xcL`Wtydc5!p?!q)C2!miyfG_enutFa?JlE)c;+8V=UalM8cc&bxXRez!B&nb
bAs=L0@8XQxuWIk^eOVfp-4fnExHNjK|c?!>*G&1OSo8xa96+@MP&6QCK8qweLp~lxcK@pI5@^vNR~|jE$8!hI-D-Hq5NE7ixu<+!1}kh(gw`nLSxNwGMHST
%Ujk!>HNLra2h^xwqnkkdW4vo@M;S+dH`(xnYrDHC@qO3fni3K&bq$&U=_dD;-c_#IQ=fO4!rGHR#e_~m6r$t*v>68PWE<<ItG)EiV1Rcj#T9O3!8Lr4XSE=
$E3-{kIdTql3;pk5ec@mkl5%Yixr$h7br=5cY@?HQfA%6KG4eNa@c(1m=<a**#$T@5`>Oi)Bj^Tk*tJoRaI!aFnLW@X#aekx|_b}D-3lZH6RmMt&d?nbr#0*
%v=&80(i-Z@wDP2bjn&seZg#LXDo9O|L%?}QVo;Slb1?}d5ZlPUd30nGFt#c+2s$hwW3mqvyQ8N2{yB&?)i12mU)G=Ux)woQ@y=Q=n5Z|az&X<D}bSCpXMOR
4qBfLgnx*(x@?svkK)MhlnnbxPk$1seBdxu;&BxjxDY@@0%I6b1Z^&LmEt2hi!HI>Iqe2ysQmFFDuF_SFckxjeU>?mk9EZ~qs+zthBYM`ZtGu7eSWru!1&%x
z7@xj*Ta5d6+tg}kIlO7gJMvvlKxFjr4hhzu;|i-JLfMB5|;_EzBIi@j?bb{rM~R~*Q3~e2&XF;G|Z?Z#a@-j$Y2alCk-FaX~(jNj7-Nw@BhhaY)JNT6tqV@
z~eAuh_YV{d6wPPX!6Mhz=)S5`PVb#uowxAB1PY^Bop}PSGn3C83hK6n@UytdXN2mE~M<SH3tEVnj9iq%-!8tfs*9cz5eZ9q|B*?kLf)IGqftVTV3lrdno%N
?mT)I6$%(*DX8JXFpDj=5kwxq26jw*H^I9T7Qn2!__e&{3W`hlQq%vFSH>kb62Jt`>S&gC*g<xtR8=qp{Rz-n_06KvyNam+MG9kl%YXey2w`hYvS5w@OyR_Q
^?_pNOLr1NwP69h`<(XYpG*GMEk)j1-7~~OJaMdr)&py%km{&l%rw7Irah}#K92e{OmO$~f>|AuoAwS_?&1A)dQ^hxuz#f&nQl(Ls2#updVeP@=Ak37NHVcx
sUs41^oZT#lEU1w56zjkof+zOAm*#9%26S(KoBdm7|&Basimpj+8v78DUaOB|2{}8eV4mS|B?r#L$sT%N^|nyr{^7*q6lETIwT0mIm`O+q?^=-G8)7$*<2s?
K!#r5vY13{LOtnYo7G6NOzo0C1DK3BH*K|>aJd5R!dpLVXDH$9<t_HahTBAGrh}zyaQxEIcCk!z{X;i^>3dQQ=Mtjx6(_l>3u=&FKg<!QC~KB7hM{?EYi2?i
zRpk!#`+*VJpq_Uic)7tl+uSo3dYCk8uJhQg-UoaPSFmvrqU7vX2yY2|3^`gKpt;Ccrca;4gJNgs(u$eL&Jy&cPWe}X0)*}TXC^)DP$fdaOT}s=bz<1<s9J+
VExo}y>1PdKAxzCV<cXmXqlO5yKDRE{gvfR{>RUrOcy%k27f%N*;)YXb-a)vWE&DAaTc(MA>YNn%HuD?Qaj^u;x+b^*T8vhM?^M8`!*Kx1mH}Azsu<Vmex<(
5V>4Z3j!@6D2x4hXL;G)BrPMkQkV$JM0=%EL_@(3(hBXc)^M+YfyIzT?QKPCzS`khrx+P$lgC3ZbAtprC4HLpRZT^H3YE}jFs6fq-qKU9ta1M`75Ql{9Kp|7
*ayxtqeCjB&V<)W7pq3#hc*%H5GH)**#G(?UMX5vhcp=ox3)ykM~r)Eb_1bZW1|nho2+Mww^dc*tGFfUY$*yhBA^>#?Trg#!VnL|1TDX}c$`(I{9VLk++pKR
BFtpd!TO+0{7j;=79?l_Xegez2G^j2>361IabE{^Iq~7z=2ul>J5^#iCKTceG}b|ud3pJL@oH87>ou%;iJxgZoqBUyWMoQ_Dr8!mzXd(Fe@64p@Yw0y^m{Bi
pC*p;Yrg;*x*0~Ka0>D0@?esES`1~CGeF7UkESyG<JN|&3jX=*%64}EHK-WTNEr#NVWzTLXBBmg#CAh_ia@m#(&5xwuG`zj`LyUCulxiFrD<`O+XaW*U48)i
gFwcHObaAxR!B-<=<5;E7KdU{h>hfQo^tvnWE}33nU7K~!RZr3<}IK>sPoCzy(Ip{Uk(RP4J=Ng!Al#m<cw9_b{?+FV2bBxY@0^F;8Opg5;9mLIMo;GtKy}L
!{U-pv3(%^dD|nFfDx?9=CI9L{v+(f^*h&O7)>9heKDYsgNnVP7dLw8t`nA`jL&t#9W6%CPR%r9U&LRswu6cZ3ucR?9m}JcpisaX-MzyyuujJvCGGeN@8T4%
Rl!U-a!Liq=_{XtPtlUvTlL~}TEm}jf+m2*Nj#^MJH_7%S#*F2t}9bydR4Xiq2ky2`7644OfY2!Oh=7Bu`EJ%Q4gSr=^dt86(MHHenb)ru>Sbc1Mk(i&0+BY
reooLvD3<cRTNhXW(OtKj}jHEsjCf9N%;I)r77J5$PgYGMsy-kmT)I`MOK6rk!BKf5NP1Zv%f}=4Mzc*t#WmcT+@DCwB3kM)zavKzoPG|_Tvtontpe=ty@^F
=kL2@cll(l+zUX9{OghHAAMghdy|ottmtrcVcfI~!^wPkAjgaMYr3-K!MZn!LNPguWClU3(qYN3m#>oGa0h5Jh}coy(M422I`<ijOU_5Ul>a3r?ITbZ%EKSy
utBo`Gy%&o=KDfbN={f}>P4>cSO0`l|CcGB!7DAs@7)0-fBspVxO!DYcid$GntbF2>3qSQwf4O1Pljr6E{uynXuGZRv;VPBN|=VW5{){$j*y6cv-kp_8NViS
@nDn4*RA4Iq>>MNi@@^q+;m}~U{YLcIUpL3$xIb+KFV;FJ)pvaH6Qm6=kthgbA)}kZfns%;#mp1E`;X|S7vy)FPvkqYcbXpUmT#&Yp9g~E$1!i{77umG?3Ly
L$2vfW9jyFZV9TUi;Fh#L!NmB(knj#9E#MBiK%En8(KMB+LQTiwy_XljD$A#NvV=&ChEr)VHLF1z*${3S9e;y4aG@5LXH61N3T!~CDt4o5dx;;&vYX;hjQBY
Ko4sVJ&VH^(FR&cJ90zZ#qSJ8{qP82odthd@8ghd2K^GjfRU&`kd}n7dTbK}AsUMJ*aR=F6iT*iS;0M*M5YAj-_=FkrAM9CoFivy*Pn62Ikv^oAww&cyq#)G
9C&v3YbUiZmOXQ1$&$dD9ug9*R=|}-Xk?-Qsq-l`aoNluIEwmLgN;GsexHzuMhrguTaBsX;@63V|GC0`TeAsmP1555b8BV$-%BRrgwN03#bRiffikrX7FI57
1TctMZa$pEhyX8}WwVj`K#N`BG<SZNz=(%-)k931w$n{=cR-7=E^>=0Jl`H*gD$6M1#l?JA^wQ0VLO?%uV)i>=&%+PgcP#H>>noHC49Izg982elm4XQMivgJ
)c((V;zesga;<^Bm9Mn|0wdJTq841+lzW?KM3tqO4Xa$!_J7jd#YjU4-T)3AefX)s<5g3LfMi-QEXB;ELfcZQmZI|FRrVP#D|6A(lS}t{+TN3SL<tGZVdA2G
B}0e^{X5*ui87%o=vln}`8fXhk%|G%QvHPp`}bGr@W36KjC#u)fWt1j9jr0wZT=E@DWoc-ZEnYSe<d9F<1^~)(K3bo+DI2>vB~0sbMo|j4sf`z$)X@XYopH*
B!!tVx)2G*dI&g^G;tVMhTRXT)?tu&?2ro!ly30fq>#ZJz9>DoDGfdP%BqFl#iV;**@g>ZnL=AdYQAaBC-0VM!Nw!+%H!VYMk)*7NamhPN!pkT9Foo4$*n)>
2i2+nUThnNIn&H}K!khpz5c=D%jB*kc}2ScIO@Jqw&|bWBwQex8+{#Us6DqWi`wFuvjZBIuKo#T$NH6QGg+c}b3s^D6fnoKRdKS}&I>$l$oKzrw;aiT&3E9Y
=RCWpvm@Z~LUfX#!q!!Xy}_r(SqX3gwiiCRc`>8x5wiV{af)w8^6E;1zlyc=#`50`$mp#9{5FZcy)TIlC_+R9bMo&~hX0WM)&6!|)i+SVoWsI*q>nT0eMKVP
h@}iG8B1<(EF??~!!@;Y1UMtk#vKi5(#I!(`OUBy>(%UF)_WXn&*2t=^&X135<wZ}6e~w`HcF_(8G!SOc$1URabgQ*1Z3jB!T$X-A&66N^N#r`nS*rp`dcZF
lx<;-`I`AKIuQtBjUK&0Hb~r?|2@2VeRT|4PdKzT$A@(?N3zWA^@gTTGNBRl+m^W!F|9OH4d6Jxd?TiiaYBfH=08fd`R5=-PkMe-A~zae=xAB0>S|k3oj02O
jfU!N6A5r)w5dP2-*s=BTRaPhngZ!uW@`oY;$wq*rapeXgL3+9k3J^Z^p+8f9^MIXYC-?^XiAFRg=eQ7Xjx&m5Sd^oeA$`7raYb!l}*sgJU1e;Iq36B_RTH8
S*wUAE+E;_y=j7$I$s?uS62~ri0blgvZ|{k{WTiHHWy|04PYc_xqDgR!CV-g<q0~!&42T4sAg4DQP2~Lbt^S+hyMO?CyU=S!lNYANHvGl<evA&4&W-Jr%(pT
)x=Lp_^vXYWM7^Z97u8XIZ0NSs@1VYEyJ!k(hURD=By{uN&s$t&na;8mQ;t{4uwPiBX9JR#j6_GE=J{#RpW`}Jum#hwhAWfr={xH@?C%jZ}Xa1SDZu=a5B*^
;C{Q-TUOq`$uOqzi}@8ho;9KSyRMb>kSyGHO@tZ&%nOoWgpQ13rQ9<V9vo!?0*<ZZ+4K{{Shm~D^+8kNYj!qfn54?hjNkRF06s(a#X+`0Z1)CDEIyO9>yNc*
jS=M(r4#?Q!OwcDsn;vz?FPx65q+W$Wnj(#iD-yGr(ujnMRF$)p0czlkdvso;9d6wd)LxTfRrWDkZvq^$k|ZJORsqPzt?QaFQc^$dc+w2EE(XRHAC*DOiED&
^=n%E@N)1&i=TtJ7a0SbjBYk3CnDe*ehA#zPRrKfsefvBZ3IcHSUka^+|W$24SuYT9Eph$Ozl^YN)TR_ANB)06!SPG9mj5J8%Wq*nQ-!HTj*u1DRs*1Q^SC@
qcG8a?ef*-?Ln710U_qV|9)7Pj<yhY_qk8(?@_l%(AHi1zoFsxlJ6Lg{y2o3!Pc#v78ZTT(|Xk;s7PQB9iK5(^>PIJWw{(KM!RN0zeW@R`bK~J!I{u^71p%p
lEYmZA&tYSukJ=4@G#L7JC){V2A56U?N-rsAXVX}2i$j2`faYGO#VNzRC$O!2u)LVGp(0-<$#ABxhWUBejhb#JXYhA<8tTZN?x8l&V@vzQne~*;B3*oh3=#I
iRTih%J2+$IJ2FdpF&CeDa@&brKdDMQ^|PcS?P51-hPf<#-=Zc=M;5?4c=*Rr562AMh1I$2Srg!<u6nOe4i8_&Oe<Q5hB_g7i?}f{Bg}a*?Q<gDVc9bsZH94
m`C~vcqABy?q~zIaK@@2`S%CIxNOZ9F)L1<vR1>Xj51ao4llP)LtU(<UGx&Z4}eEie`;`?oMy~ZtV@RbWaMnVpWnS-V+Q{@w*B(RP1nA1^SRvF|4m%?`bG@}
>@lOZa0~}J`cm>y;Dzn2%Ae-99_sD5`K$af+WXa3--yVFqEJrJExbp*Q~(}tcTr`CibWbdxA$ze?o6Ba&Vm9Js(OzX@~4>V{LrT#&`?Kvc;7`BV8uYFU{Bgw
@gN<v(1!Jm>_>Dw+g0F!*;aSE_P(&VJXelcb=b2{H|N+m6sWU@!5Z*%_RyZ8HE6H~IJbzVA{=yQ2D(cAU9yXlH#ZryG<S{TGz<dHU*7R%=syhup40Eb1P!kp
mC|tU>#Na`cDV0n)`1+F*kB%fF4&*Y(Qux+$PEZ{IGznV*dT~?1~hZC3bWBIzp|Bu2<qB#LbCWei)Z@#TyOpGWoPq9w0^S=pSOWj6Z_dQIlyDBrh01)>dW&n
u^TqHQ^Q?aDvTmm8fmk1P`PL~mw#K{dgPst{^b>Hw;KR>f`swEDc0gsHKk7f5WDKO4ekQvrDum6GDtXMB<URAEeq0q(kUee-{tYw0iJy9WlTtBO{1Xxh$->&
$L++T2s$LJQ;q)LX{--q!x~TX4eh!WgmI#;lLvrjguuJ4o$|s|zLrGiR{2>*?kK}=TP$UyTPUchypO!9T`@nS?^}>JvQS9|5B5Cu!bxj<BOlapJX4WJdoPo+
ZDsO(qv9(oWlFP&FIZ`8t}A}kB`CS*FY5wcI=LroF4K`QAuC>)&r)vy(l?0hOzhddy%}nur>u$+0~21Qm|FDeF3ltj@H(ENLl!ZFL=xVd75o;uO;_V(;O)5T
bd#bd7P7*EeV@$6pk=UxTd!1V8t^V|)yM0NOhNL4y-cVJTsl5Q-I^uhr(a5;iG+XR@ixEWhoVba)oh}wCLtq$eZskiHrH}8lh}Z0A9i9S?<FYh+k8@zIyKio
^Dm2NO8A0Cl?5p`LZJagCBQf4l@9#UBuW+@sBO0+7|vua+Pl(A6_ObxjV>OX5Ry4}ty@Dx)q9fv92f`qz23TfZZ5RIS%2;qRrH>i+f|snOQ8+nIE$U-!*=OB
$S&TH(()mzgJIT5uxEs%CY|Diq;3dO(5PBmYUHi@Y#1NkcYjPFpmM`W^BD5B@!G@Vkf(Qe;ADr62m~H-n6br6o8<utE-@{VJO2cWr%bUKkiLKJ&EgWtC3wAq
;z_|K|B7E^$D{Rsuvp)cR)Q}I!%Hytv=J4L(vkUHBD+o`ChuMbqMRn?jSDruHMxg?$_Xz!8wj9uaEBb#kR0h}N&S%a>cX&|MtQbqse-kIgSRuQ-FPY>c0rx}
p=p}26Gc1!2anALs=allqVs3_SR{v=3!+!+RZD|9Ou4zW@u&D`!lsA+KpMXq|8ZX#upog0=%E^P)ra2%m4{xHGzkc?XX)r)irIMi0-+WEaxUTLu;U2#*RqIo
w-XKz`vL*Xs6Va6m*Pc7TbnW}jF1v~nEbuJVgH7RuNw(0yzcs8e&_znqNM5%wQIi}0)h`%(4);n`y$2jP`Z_i*l1L!P+3#|Vw~uN;nqIL2UKU|LNvktTcMWI
>p8|o1_yABwuxL;)#RPYY)<DRLUKQ194H-qde#_}K^JYDah+q_KgaJ$b4g&j^qZ`J0DfqH;+umpvDX6qq|untWaVrnW?<YJndHV~U5r*?RUi6>-yu!t6(OUQ
Nh=T_S@QpSen{jGa9SyyKnYu$TGE(M$~Vv-jgEp7#|3rb;k$H+bRl$D9t2z=qksd{rl|nPhTS_64foLPqTeUIun`@1*2ZZMD`t+l9&!ppJ4JnQ#!fCBkLkV^
K!ABnFABk3rgRhVlASRO9f}*@woMUTSu?*_YsZlL6*nQ!tW>i~)hLjy1fmlN@I^%AZfN#3jk2du(`B66(=tm_Hx!8LNGvp^2EG*9$j+f0@QG3KD1eBQa8bbl
>2s;ZQ*`=@BHYG_B64Bo=)sSdn&@Z8t)r>q4W(pcFVz73W;@Oi{@O`i4<Mk6q`c4zF<n{s)<5~t`KKG?nvAFRwOu<C>Prxs@Uoi+$0u{p)<j7%eHX+W5O8Xg
k7?czH1lwbI!nD=jY*atS-NK2^$ev%zeo!SFW0CU4|$75W2PGzJ>!EQHW<;w>UNOcc3xawbIyarZ?Y;0D1w`YO$8w=jZkm#QFnbg@~J7q9zF%2=A<bC0an_I
d}l-gmVC8KM>8#os7L<!j5{)al}~$*T!=h^_a?zft+W^pWr;bSS`ZKrpi=xz#~Egui=3WbL+4Vy96}x5Mqfd=^!c+NE-HBj*RS(5zk-^QCx66K2LxoVUo@aP
$2avI1uuMBr>8`|Q80T!AGC9ROqFhpUgoW5xW_O!J(T7gI#AjN0{Y&oXzodT^o^cV4(K_*CL@TS4Zarha>Ol4xJ5PS=Dr!VSd1ZGbTQ=AGKk^90oSt72-^Li
`zEvHRs=nSY3{4b$~^7f=1uZ_-z8|V-V^88vxw-Nh{!veS`!E)wy8anY%rv4-)-9v3VO|S&(GhW)MYN6puSh8+7#K7LN)rC2o!ele=)v|2ZB#|n@bUzS_fRU
x-%e5?-Zz;Ozcj??|o3|*>#`T^IoD-jFKaJ4XICTSkZ@pz#daC=<kFzV&wNO8o&6>TWJ@WYqL33Bs~ccvr4;v)-PCT=*Du-jC(!;q0k86;EP+TC99u##@E<m
_|hDIp$&WTQuBxDks{9H%4z+rf@IS!h-ETII!7)qMKK_#_$0qul83QFtQ{2*xM+gBZQfBH{q8T66LGlknR%iy{wh1_7Jd7g;%dn!2nZHyFNF<*{uE2bO?^RF
{YysRZTTyQevQwFIeEAXUBC}NMNesbyl7Bw{ugQ&IADUrK-e<+O&wdihd75o(u5&+L{o^be9d4o*&nbr4OP|o9bvE%miM5lB{&D~{r^HQ(wP$G?2R$~p~C2O
WH%;KJp>(Biq-F!Vj#JWeaA@BhI_$8C&{3qr6fxn5h$7%ddcz~e@nKxR9+wd(9E5%>USRByuzuyVhC|@j3f;>nMsgvy*rYDq{xo|3Ml$VLo^0%iY04^l4gs;
pDb}Q(MNNH&biZTrfQUnZ7|7&C?gB_jDPThP}#@+FFMpKicG@;H7|_D^W@cKY0a&k6e6uj1Z<&fYNjA~IIJ4*-d9<SvXXxjX<{IO3uw<zH}&*ru8T6UO6cb?
5w>nVJJlw<cxz9oqk9UA_a<^h5%*!piPaVD<k<Q^0b`6TaA4w_gM#&a4~LFI#0@)m<*Me#URow*G3V8o{6&7kjW6Rz38E$X62Bs#fQ@udN+)eNarp+7%5$iQ
0$K2|?HLJ~iH&*SSlSn~A;ySpP2+wGztQZV7Jms8AD+v?`2&5iQsjRny{lvC8Wal1A?W-eM6`VS?Ft7?nqhq-&!^_J#+9|~t|N*JE<khke@hPAPzjNr%*)dG
qa6(-{~S>6K`b_X*?YKGWj$k><Q38U_2cY-%zY;TC=hAcw$xs(M9$S^@hDZaaJr5VptB4<K(YB?e9%djkvC7JYwQUN%oLHlIuY0a3KTrWJu$eBwi(y<xWhVQ
<}xSs+weacCQkI3#(SODWqZ6|;Y6wi8_bAl?5#Lazy<o$1re>etk`};Occ4{ZPe9e(}(mO4^d9br)wAs{-B9m3wsv0EgaFRK{eMXpuh?HxCSyl#9ud)dU4>l
4jkYkh)2+GyQH3q_Yh0->3}6_owuK@_<jEFYHPU;6hy9!N#b_>m<0k{0Zi#lWsa8^fn3WGJ$lT$u7obrRxFNN6>0x!D+CD$qm=ki!3E_dqF2-#+_T*xnadQj
>eQ0?Z4Er`(h?Mt-W3XgS#_wtp8Jw^123Zuj0a~bP%zt*C+mB$In{|1RB@@nojVbM_rs6n_)3s(F(-AJt}5=hXL%@rMi{s|M3fgm!EfOabY-)5EfMQ~8AKDt
p^ZNx+jY{yHPK|^X6bWMsXyjn_|4_J(;8#LWg0CAVv`AjJSb|oOJrSB-rJE^H)3FjVq0~+v8~(8d8YdFr<326-1e}VH*0L^vb!BLIzWMQX!<yYpS@tYS8b<;
b?B|$bn^ACiRzc6IMiO_lAFs4=BUzd&v%<Q%+Fp^(Lh0T3**Kl#o>52X}Qzjt{#?up_Fk+&cLafStI=5+LlvGz3ZCcaGA)`x44(q0Tfi<851R!Q4NOBe0}#4
KIl@Pc2{+>C4Wnke^2<QJ|xZ{;SVB#ZwqIep)B>k016f{{LfG@YT`}@<m7pv$aJrbTb(gVQU^YvsMskjC;X8?=bUlljLv_W+PN{*@ZdtgqY5sLkTE(7heMnu
HruCMnW`oV{snnYlAz+TF!D5HBIhDyT!VylgZ*$=A1LH^uoty+XnjOeRy7Vd3G2z#*B<SHw+a;h?7L|pe=CRqb!<=tgGh7m3M2(nfx^(*n0s$Jq!-E(WR}Z6
qJx=fj09QI&iE>lENc0_LH%P<TR=sWiruyS$H37TP<UbUY)s7VE_V#r$z85uXA#P`N_lW0sw1ZG<39C3<kF3^++MEF%{z{;lmCN702g27&#zGfa_@d6Ab9IT
YMkfyX#II1U55PRnXeK0cTSKtqC-@tv3l*pX%h~PI8b!_#u0~Py4q()@>1@~+xLfe+x)me=00?xgOaZ~r<^>c^EE9L1%3?P@Nham5Gc+XK?wrqe*7j-f{9|m
{a4U3i^<}HDHEY*af`CCZQTm!BID_8a=-mYZX`dqg9~Oz=94pbhGkd07RiAdrW-6ID8@{tb@o8dV6pH)I8rx3ub`cM`1~DIqqvBgp{M_oz%^~y_qY*AF)ASw
89mWzT|pO4*gIrO(NkG+Awjzil$P+T1VohaaX30JCqYCY*(PQ#82MSa{t{@`Tld~|@41<x#DN%zO-)$)tC;~x4kD4z>zZB_Qm%WiF(MF1pv*-{HO8`V{8YY>
x;%z*TDfu_W8hDo_ht3s<@{2I$6hkH@Y|Fvi*~oKV?yr*5@=XYqreBPG!4Yat$OK#)rB<uvmV;eQ---pIxo|cMq><Cc)phE8tnj1Vs*j~NI)`s{yD$Io=xQE
Izzr%%EL6SgB8IP=3DAmx@CF5LtCt;L|YoYL=;S#O|M9W5|F_BrP;ZSb&~xC)h|X1<%~Vntw0uX^uyGul9!ZyngKx)mBRd8ip8@fGIz^lBn?PDkgd>UnWXhC
2fE63hLE#hQhKN5o|xc4cAVH)xj-+_L~tB?Fk=V>bDZBm1g!xHTwh5Xi2z54F<ZI#d+UR%=wY+u?=gL`sH!$gVaNe~#5)rSx5|&#8m{C$@3ZvC-~@i2*07;u
o2!uN6wW{lYl5NV01gxYwdIU|_*C|Jb?eu=y@$I49EilCk1KG}3rLXM?cpOuk@~+%`JEl0ik&x@wnbAtRl>2mVRu*@S<WS4VX`|8(z>_t?_x{)4+075&_vu<
M>*yIwa&*!IW!;5z{R)PFer|nVwzXjr}+dN>uXTq(0STD1K5ck+t?`J1oO?m%6+@$?^h;r5#d|(>MSxczrJp)GE(HY{sc-K2rF&SZ@c~k8j~)%4pd|tAi>w(
-?`ZT;++@V*l9sQl(=K#Ou$=Qg3#fNq6v-r<3Za-C48yug@-q=IwT*q14zgymi}&#vD!I^I~)GAkIxu^Xx`+_b;1MT-_u+VgESNU5L{!ZBE=BPds?^W(NVz(
UC+@ch&9=bM6Le&H)y{d&zyEM-#_XCJXKZij8@&oVFF*9Q@^iWBDje4goN7y31^*m#Bar5a=EBKJ*uSBrs3I%U9PaR6DMk)hPop{Y5R1d3QWDP5zk!g+dGK+
fkga!sf`fK2%JMI)M1<-Pt<w&pDVQx0%Sa9wnkB#XggV%Dv<I}JA06TdKZiqDhOhW8EYEac4`D9kUTbD!I6rKx*9Pk^39>ZjgmNC*G8xfL8Sf^RZfZy%1>pw
VTo7-NC+J8KzNJ0S#;T>3A&svxg43C3|BBeRojLWE(qazwcstKt!QwgI6b~H(M%sX0ttD1!xZS=mwhW6WF(4Ug0&gu*unHBmLRL>M6H$iqqZ8ty=%h)vi*J=
lX0gv7f2X#8rzeZw|K*QPwzbw3o7WJ+B~Jn+Kx-Z+v@H5l~gTPf9eN+bHlJ8T~2l_odyyfYSHMTE$jTn@~izRodMn13lBMD57Y10BgeT3r`nM)>7RJpRj^HP
RympYi=g4biPQ|U!sE9OjB{zqaXgk!zw+NQCmM)PJ%4^vRHI*!E~F@;Xb<s@Wa7Q5*kbDD1rqIm4QHD`-^|Q4Q-K!K+<kQJs%i8Z$e4^#v^12HMqxV4SgtRE
%g_F4V}idP9e~7HD0p|#AX>Q18v9jw<Bt$j-<G=to#4m;Z6Pn5<RZovZEypQ?gmm%bqJlUK>?7&M=J45Fie&qKMwAf3OV3V3CxmJ3vjB2^toec`&5)h3j}?r
TSx8hhyP7IeYy-J4e&o}h#Q?oE^m3i<#Z*jM3JAI!`^6Lt1K0Ecw%QXh$jhcY9Qt5oHU0wt=3{9fRkN@!-nfp>cm~LQ5_xmA}jF<Td&pVML{Qv8N@9&pO;GR
mAKANY_8oQW==nAmB9%MBxUy;1k5D;0T<tO_@_j!yk}2a+??>yP7RNGk`sH3Z!vfB+rCAbwjje4JEqI1{~Px>6z-yEG_#6FwZl)pex-<aiR+%+>^lzLkq(8K
N_J_?)vI%>mW3`+>azy<4gTLOeY)C-D}aC<j5ry6Po4C7X7LXPt?zJBP%YAdMrm}OwG)-S;c<0wXcuw%K0+gc8z_BJYvry@9L1=cYA3QwbG`OFxSqNx=%#@b
=Av^DGgU?F2r~wiceg>sdo*p31kgZ3%x?HxeiM;poLi^l1Vvi(ATAt+mD8n|P~4Bl+N_3O%v*t6eCqJ4F_CRmK;i#4^Wtf;!lJZO3ZZ&=$8H*rS`#%5PWOzD
2EJPcZk$NH+CysVC;~wQJ{odEaCZYh1GA;PZ>)X5(Mm|_VZXGyi&o+KsE#zwQX=l|8N^vFXZB^5eWuhg-0_*RDwtdigamFr2olGdZ9eK;WeobA8sJ6u;}vkL
u38gsh>Spl5TtTpv61tpQ?~V6e~Vw^K_pTJ8o29krA+@wN_)C+cc=n;x<Pus6zYz?C1R|kve^(F*Mxl!xMYQGm?6*At=^_GPX!tTnv_erd!Nm8A>EWJZD#h;
Py10&7JPgsTF@UaK~eRVwJenEw*wnk*NUqS?o9uH2I&spou~P)n2fdIPgL<FQl=JI+Gc7MBK9`6)a2=`6Jq?R%gYKT!#lA8)DpH3Dr9hjmLPgk?z78(rVAIr
7r0Uj-}q66`#d%}f{=`Oo&2!j-GCyZa-J=LV6oNmlHJM~Xs~IfQaxzVlc3MN7An`pxNI=yS$hsBLN*q5e5!b^6nHCoDvK!?Hg}p7_iz{w+JS};RKf9?c3m#c
L)Q}r+kht3nOYT{;df-t!dP>`F#0vLni8z+sCTU(Ss-mo5HbP^xS>dJ7N6t&Rd`QLgV={W;)zdIx{UBnw~ALdU*$c^IRDO9H&F2R#DW}wzxq{pO&4gG*w`SX
j8U=L4t|YdqRXtM*Gj-`3(HjH8bG|!?Jh0(lXE^Qry1^l+QQhAV>Yh<8ouz%GlQ1k4+=8TC%MrEm6FWdp{1(|UnrExhnK0<cu|~dM<TxpYLh7LO$~IHyaA1z
YVLGkNj%QMu35oT_d=1X;yaHcT!j05>p^<oBL%072Z`i2#ZyGGB=gY&q&f{$aAOb|0BV6n$U&EYwrQFnB@t4!NNRTt*yQn@70r`ny1F51PBd?B^e)-TVNZyN
F9#YgS7S`(u^eU=Mg^i~HkAI+t!jR>LLy_UU$C+JvjQu4D?HHNRc7+&G`QhTI{A<wh;0_?1AIok1wEDC-H5nne6;xdk6APk$JdlaId~+6{KY0`3uQK@Cw%OP
%9*^u=cg<{!xooki>E~>yAWR(`$I|FFjy7V`hHCVljMp@^4Yl4s1R#Ax&`k^@<2;uKYy9s5NJeL7bH6da8n$_4D`FwZuvezL=@(fPiumFM1Ql~oJY|j<KH-z
OXoAHC-3dwxx@jDYDH~MPU``*Z~ECk<X-(!>&Qwr$dbHwtr!}w>`_RKa#C!}+(&Qip3C{bQ`uh~Kx2hFKbc=!-u0fGk%ayuL1_$+lL{_~+T#onRM`JJc$cS`
*gIxDiwoIu4t31)?i6Uk{!OfV9e*iP#}rFQ%HH2M7?JO)EBiQEz>0b>&`~IzgCLEN$l`L9L%3(|R3JwN4{l2O!q`8ETFvDaSC>yO)K7*pVd5#fzugvo!?z+G
<lf?JiTNVu9rWJnH-q!jtU?25{u0{-!r2o*dl((gYKl8hOR%kE_B<S%pQ~GW#<o$;rWXpOP`HPC&(IsWv-wa*fg4sx%uVxQW4c+><3NmD0TH5sg2>gK!k<N1
xuJ|zEc_Wc`p;9P^;&z?9mQwp?NjZY|3{|lm-kX_Xe!1~$5fDk(a6Po!ALQGTYkU0s`+#rc3g2``YxR0(!=qLcVF4BxZnIA4ZcK8yJn)KR5&q@JH?6KD_A4A
FMcFs<hffusR@-@NU@Pq3{p>_bVu0osvFl}LI6ilGRZl@N94ED$F6BuS=`2dgTEI1EdF_L=q>~|5}T-K!2Tmlr6M-%2O*R2bvC`3<^R!f<v#NxlkfDQe^JU=
@jB!N{pvi6MVwRGc`Z?@G~b@4o5a_BtCI-KOgCn7)1o{eg6^(tijL97mhK1+$aUk<`>eWq-%AvIL?|O4^_7&wLvHwlKr$~u$0}q06i+aY;vW#fOr7U85WJw9
8Pe66xbL9fb5m{>KJKXDjJ=II^HA*;CO{jw2gJ6rp(~VGx^ZvdB7&n2%*!P7OUBb41hnscX-$UqQR#!L2G>s(LSL@M+iv(+H`=QP1>Mcz7=qk!8@={4fe7xL
b-yPl>}=2Bli9HcfnfxjW*0*DzuykapeiR6`AsYL=#N`pthS?8cRm*PKJkAAA_TVlRn(q|etabXxY)Sa?qdmY(-7ADq;*q<4(af}Z}S^#T3=+4bjaeNhm|YW
w-$g18D|`}MZUY!vCQC1wVJATT^u$EPR*W))(z%%aQOISnn`2T6~RDha=jpJ@P=y-7YQ7pO*261#UhFrIs6RY%Sv<dnuH5m#9OnD&%MMy;@2SJ*!=F&{458P
O8jS0Q%_u3ABeCsZnX;6JU1amXn&=&9;toM!`XWneJ`z^v>><t&2y)4k?*F3a`vxyNIDp2?SkY75E1suL@k%tpr;K+F{Vp0y*lO7xZnSXt;8O$x4y9?gA*Yu
sr2kSe{!Fa<0s6cGu;Cs%JM(9+4E$bDs&v8A|Lu{bcKlbtf8*+CEw~|MsTVtdTEOw3M-#5y_lX3+R~SaSdhUH^8#6^&)F{{oHu+)aoZ*BKiQWn%z0Qigg=U;
NSAR;-?G?Ti{7kB3PHg(*NeH@-asU9NZGGX);-=<>EtnZBSiev-6d7ceK;3BbjtHBxT&>@gy=Gcm({PkJlvx8KaT6EA=5Ps!*I53+qP}nO>VL|*)`d=G1<0j
vTeI2tiJUFj_W=*-i_yF@WAZ{Ala4=!QYwKKRV1Y1Kr-HsHVyB*%e>dgd&gOC1RZ(ze;_y^+gc4TAPb653r<u*dZW%BV+ZZXlPOEYuD$=0&rCPN_(20E>*NI
g0w6!Mn&clVOOqioZcP#ueH;Z<k!>)I(h))OB|7)A9cS}w94NmdKa}?9+r}73!ZH&C6l>@O$SaSX(3v)X8W`_EEHkdZ^wIB2|#&U*$bjibVf!>Hz2r-#Hs&o
y8GAktZRN|uWtJ3^xpibnRU&fr8-n5vxmQoDaZK$py>^bp9eKKGG3-3N`2zuwA1W+lu0f7azxrD#8D#SnLy9UQPgODC4m?8g*aGhKuU-}`%J*lFK%Vmc-E6i
D-7r@4_|&uJt{T7Qqa~xSSjemO@BIC?L_gB7`5_FtooHH&spUb{jW5@2L`xAi6-x&=Y3u%l%?4E>idV*Oz@Wj36G)U49w@2`!;A-eHMxQX1SCP+<^c6uUa;=
EZ0B^6nyKqKu~%l)b`U&5+mG~D?GaA;h67_96wus?eR%C)1d~%QA&ywrBOox9Wch&$riS+78Z^rylBkJdAPfuaN8TY9nWL@ENj%nsy#~;oY!5K-T+0o63{`0
HBQ$6pr*ZTFB<;LO(KO3v>Ot6%?+-BkC@Kz^+HpwX|(`CDJz4_U+8rb&_YZO^J`{Uk--3T`c*MA6(m#(zV0p0bhjI`P2*ud>Ci1iOjZRho*X@|F;~O?8|CkF
12a!KCx)PX!#83Arn`5x67NtIm$svuJG6oRnd+vx_0j)N#9jhT+9M7_oo(|R-m`Z+5j+(4Q%)yCZvTH3#99_aWFcf!e@Vr8C}a6>sHhh!(DsOEWhl_;Q9kbX
2vtWn1vZiRERbQTp=Usa1`SYm1oRgzqr%+4p6)B`)MhEeCVAVrg5tTq6dZTEK~Pc*EsaL_2JIo#o&t7U4LTqs01CwaTxlq*n54R-W_1<pJwxS$dQf`J<!$MY
8TUdXnl32Osu9i!|0p4%Ea+)afas+MK!I`<WqoZMFH21Md?g=6H7j@<OG>a<{9q;KwW;H5|KmWO*UyA%3wxacSEwXj3b9iKP+;T~^$PgS>lSx5SGLy+WwVnN
*fozopzc*3aH~Al7t*JesyB}j`c8s0o?uN<XpVOQ3S7OS{C$bib1P>6DH%l!u{BHi5>6G4!K#HltLojFO-1zHyhtC`c#}|Acsgp-3>*vQTS07wKQ$D~avnkP
f>mkP$3!wDL%}z9Pu6ChhI3ocL#RGRb6cl^fF$x!)%3ez&5I}k6x7nM32fW@^UON%{F8#8wXTXKW&ZcY=g7J_SH4?Yeg<-wQ5u{7w1%6aEXe}?*cF5U6s!@I
9Dj@QP$-CAC-v{ywzvmsOccs|z6giZ7(Di(vqLc0)OjpuG4pwiJnC(vRoXs)LMS%si{Rc&;_+3o-La$61|tJwc8oaDArM%$fJBIAXI$N~ANaRTa9>WOHE)Cz
xc?8JP}b$*qPsfA!9&QQP*$fm`tGnj!8YFP(?y5y@97for3#j(WgZ1VSp>Mk3CC&XXE|ZN6_!+OPYM{S!)Gt4wVxGF3dF!7nu&~?qkSfFuWwcuISHI4Sp%F8
uy?2Q!OiG9+p7ye5lZyfRY~zna1n+GPU;IUn+{1T<HUS!JGQQMltfpN{}M8M#VqE%BNyL+V~t)NGHC!PDrsXjV_sDOMTl-|m(!4fuS-#0g&NlBwk-MH&vFnY
1sg>Pvj-!who?iA%3fSX^m~9}J)y7L4K!}04)!_rFwk&h<co1<q?UuZO<imFfE{fTbJsHu#_?3rGc?;8cOy!`V1xTsB6}+|;OH#F{84@gy%v;}axTK3<uYcr
DHIK3US2ea2TMAohW63k7O~8y+!L}2KivRIgB>A0=DE$NPo-_{(yW&#m7&wfNFniJ{s-D1vJ5H{BMf#{ja!APRH?X&r)V}9emg+flM5R{x1uYI2b}e>Y((X_
F!HghS;?6++rg)gU|T*1u#qvgpr1up?HqCk(J?78e*sjiBG%A>xd`Hqa#=P4I(yha6T-AJb_AALjKN1~Bvo;tXt>L2GOMhw;FL^xq?n5uarkf5y2istF|KIC
fY5MkMRRbP(5O;r&8IGBr}t}X{w%hg>PE8QTxTBL%@@<46s2M^D+Zvh{4-x<D~59~O9PCFN<}B=kj@@99L*&L<aIu9Ui2fytvE{?EsV65xFVOmkpA|9EPpFz
VAjPfd-Xb`3WKxv!&D0iugIVT&d~Uknd+0*SX5qH`+)*El+ueUGMKs+DI}4cmJ?zG0E_W(Rfo7Qh2{@1Qcu1z{<35HXycOqJX%SuaV5mm$fH+84x17$6LU-M
8Dv+X8&tOgFc4tFtjyhCb!&e?fu<_>*=@=zcd?&>+{uAPO`k`?46Vu}1OpGi1zAkUCT<@Jv-^}f|7WSj!idxr>mCOIU?<zrG&xmT2jEZ*pTvAxMv<hiLX-Xr
URkQM@C5i>!X~6ZE{A)th~ErUJ8L<}K4+hm+fA_BFhS*Yo%45k&^XXo*Dn?zJq>UhnW(}O$=ED|Ecz}B3j2(D6ny{#Qy2a8(9D&KAtHd*aSB=yJ#98Vc#pTv
Af)mkrspL&ZbYc%Z3KbqV@s|z55YhCaas#t;F-blNXcVb`}|Z@az??DyiB<HY9ccsgz0^!2K~iP^`~YQ7c|+RQ0iEJz0w;MYdJxnfDV~~XPas2Im}f0%+~i0
lgc)rQGsP{uuWHl6rt9b2!&T$0yzfLhg9StYXUWQO3F(ZHRu5hM29lU@L2%dR490`-XNMLOfg*w*2@$<?KR0JZ%sX=vZ?)#;YD4JBEPl%QsAQ%m6|qyfx?yI
r4zBHNgD%u3bJ735Kod0(4DvKm{c}b8?7DY*vPX|^*-18=Wju%-o%VDvv7v~&mQ6TkO!`etRem-a-v0f$;y^Ye=!K=XY^;~k(FX8|EL$&1%b#nt|BD?HN8#r
rUPvRFmO_>xM*qHA7isQ;p@m?%f1dd&$~PkhFBT*Bl`0XrJca?1|319YT!@|%eEk0b;_N400vR*$t@#}^wv^WRnz-*kK#1vs6Be{c|SDtd!4Kn^!(<$5oS6F
k%H3EI7Rheig}F%3iLOFs<qPz@2(j(dZFtyj1vU*zfp3Q8a?#qd88lK1_c>;AYM`+j=>?%0}13A6A6S&g%$-cSVc&v151~K<2PPP0<4xh!Jv0y$Lvks5s4if
Pvgr}oK~8q>JP}i141orE+WC6h*B2-L+Gr4=v+=|`eV~%=Xn>@Tue@tLb@V`UAz?v)Vz0C3es)Zob$U^i0XaHpFnT}MN_;Kz)-pKac(TxYP#J({Z&#|Z9H<8
HFT%IgqvmzQa>=TU!hY&Que^-ou9Yg??F{O@9Iz101O)!2_~$*0;hD@)Zeo~>Wj59a<lk^+1VwmyU-9Tk7YXbB8ht%Zu6H2lIIyiHEVYYBFr}<TEJJ*!Fd^p
3cUy}W0F#~cUnJ>4fDi4ncw5d7<s55@U%@jle{GQb!IL)D=wnsq9zVtG|vOd7Pp(J@ElU3CT(z9z-e1Be<^dPBlfTkf%ZBtAXVF+&p5*m<=vWWOqe};yeWJD
j7!<6R1;(*ETT8AR6%TF_(%?>Jr{lc*y(JHQC>XHC^r8W9O2k40?uILpBwZ*t`4+D0Fyq2OOC-$XbPBd@c)=3tx9w@EBQec^zZSXHb!)si7@j=y4#DTpn(pO
Rj~<kWm!1!C4d>@BSp~+8F|EB)g&T?ZKauO=SCK&fv!bI_IWWVX{>_tg+#&5vJe_YtwW9^O5<3mQo?>SzcKdQ_|AOm5;=d`fG9S7?XLV3{{*0@y(egnpGF6g
xaF;#LYtE?_`hOzPPUia=KlNuurf1+QI@ti45UmrZXXb3Lm2ILp?<XMzaYY%5p9`kB=hYl(tWc1$zI4{`1Oe&@|Hrm0Jg<Mb>-+FRH#@PK%DJer%x_EE?Y~N
J*f^IxFJVEkas~6j$O26&)__7iVYn~!x#&``OR2>$@8Z;MaNddoJ7oWGVj#1ONs^fGzWY;-i|=a)}8mH!j6icbS8oHumj)_L#`v6ZJ_Yr04_M)ThmH1NmkzZ
uY``c2tu&69JLFTvg{pM`MBq*uKYsXh7ulo&LO@yFiu=r1162U9>9Ts!dMFF<9JMty;}2(mGfQDSl(Q;u@@B+rr?Snm(`+pP9-yzI8&PKv{tK~=_Bf5ZDjxN
Dy!JWPn6drE2O2pUr$a%NLc;Bi9mDnma!R;(Hw^rdOM+^&d%67LJyz0)Z!pzY}<DL4m5fNtc&Tsn1+Xl0$a4-?hqUI3J#rdH%x|;yOX(tLGI~K(sHPjzf$iK
`814i%D(9}8T_{cYey_p)Ap*~LwAv-k8*w4aivmi$2;@>=XU09iuv(ENBz`2@t!?dC>K&_<X~bAOXP12a1inu$>z>~<$rIGJ0oeI&gP;=?B6rPKCXvzWx*!(
BlY)0VmCW^wA>8ttlX@af{-S-{sA~BYp2PCA`r{yoHr`SU-|gL@b5eZeIB0HAVRtY;MTP;8K8s&ESj0q(d73%5|Q5iR|~HI2P-sY4^lWtz>}R2wdB74WZ#s-
+d2G#T*!fe+>cVc3A4>r2*PEXA0D$(GwdiJ!&_P;itz0ak?+KKg>rW9`|x?71IOl;^WD_Pz3oui$%hXgI1AwogOL}8a1((E{YV9Yy%%70i7tNw92&bZD4cP1
;|%tFAsLeA3L7yV`hxq30&AX)T@~BqT4OSEyW4~y)&_9DN#58m^>E{+b%4VqNtfH1_4()&#$8`TbG_}TYk4yF0^_-22PwA^R#)zoo&M@T?bY67RjFh&1>@F>
1fxOxc4R)7>KN+l{p~$gBpi29*|O`n<bP>KB5;hQ!>7iFXU~l4z@U$iCpkPYtoMvPO>5-#JOPfGfb#VL{>6__<MlZ&x4eC@dWUR&s(iSBgcIVk3M;B*^R>sk
Sv;wyG)IUfuyA>fQDXw&L|EG*zX%m)lx^e-;F5s{$}A&*%4i!dyQkByP>5owQmNV4PF0*OKMuWrc4Od}T70k}LIEAIV5qyg7f$$|IbY6d!~^LvC)SVhpBZ;?
<vTSe>8o}Td*4KyWV*fTba<5$SdCR&fr!O%0~`Tui2Oi^9U5W!uk9FD_UoZCV-^Lb6YD<ahy+gWQT0t<Rlx;Px30;JsHs}rm;hAo0aJjZn#_h1rJIM`{cEH6
?+o!=uf1D|)JU@wxFv<~-NePXhL~u&y=!M}u)<o{o7QV@>0vGo;5fPYzzRFO@HwIC;!v-fal%!Kv|=I9UMbyEA9{bcOjxyWq?fWSPX4hvw>`gR+VO7g?gBWO
c_r4*fGcrbM*+T~p-UIG1neTM1{K(!F_Bvau#}Rv*4f!V?Lzo&y@7(0Eq3L0BxBD3&dilD>$C*(mY=Z!6v$xCs~|jV%4<ophYLbMOLWuxQ)Vmd;nLUM0N;6W
p&LeYm*_?k2m0GZRQq|$EGvvUmfL}$ki_wH`g{9&1?Jo$!PP&c2?qI`-R*T1DD!HX4v4fjhGkynI9x~rTnCUFj2}8D8&oEb2d<<eW?bBsc)e(dnS1lF{YS5(
D$b9F5`=^@N9Uw0sVb6K62{{|FM#{Rzl2U7c&2idlGxlQ(dv{!M(=uEg-K2aBfRvR4bl?HOEj<YsVmI<y`8HC3E9It3IF}CdBh5=or+hf_kk%9c-zMA*$Csd
7kAH$<8_dz3+4?1>(uSf$}&BvYc|cc1zyK(?4%AUV3)Y{KV0G>MbO4&!L&1m1&u3ZKG+}p)QWHUw<vT``Di|lbRP}QqMGts#z>AN^RdK6P%4xd69wiQg81V`
zMerrOwZ_DH;|oNi;faHt4_A1FZQ-57RS6Jja}kgl7jNczN@~HN<iDkS$W{+N&q0J#rQGQ?(+GSVO0=NI6heX4+OQULuG7y-~4%?r|MB;oZ=%t-6N}wHY!y#
@TznzIB7;700b+Xvr;|24v>cYy_-iyzP7(H(Y{|`#`*5@Mu8x(1s1#e#oB1VX*JSepR-w<)8;hUKV1)i5UMm4d!BQ`ul>>(9`c=DiR;CzbJocDY!hlwWF<2t
qLFu+)ESp`ohwb&a%^vGn267QX8;J5t6FQAN3Ln*?5q;#>jW)#+`iWH8gQd*4i*R|(fxVI_BGg!RF401vSsYGIo5jY+**nh_8Y?X*GsqT6v~+UHz&_^(o4*U
^*E(D_uhHO#4DgAauAG7nP$tNFC|H1T%{7`#aeVcUNPzeAQDVDauBVE=k|5bwga8iL0Qo;i{~%5yc46zUYjWzmB7&SsP^B3-V}dzIUOPS`g7<+xzYd-eV?of
-$t$Nx1?hdrRGoX(SjD#aTt|oW0X~vQ#fsyI2ECiC9XLiT>MP9>RR}{)%OtV1pvg~oI4)byxx96V;|7__gvj}dga+L*Vc_OpzrFohlm`_La|!ZD8D_?Q(EU?
5keq+J~M_4_YJA~Zk2gCGsYr6YYb#dS?U+;`w2c3BZ#Dof(R5xRYhX-)Sv~9WLO=?^WUP!+Sx39`Sp|lkTYKej~IEXoz_}EIL?%!UdBii!MAI68$X0pi3h6u
N<Raq9(008H7sf4EjOj9uh(CbIt~D3uN3&NnQNk%N+qe;<hy|>ORzb3SB6P@=`{CuElFqc!nK1weUyk}{!rPcDGu+~+aj{h0iZ>J|7yOd92L?s%IIq+U2}Us
8zXrNG-<Amj4dMQuZNh%zBD!6Dv@2Uv72FygOB&boKRHwZy4i}bU&L^A_EdJJDPtepvit(2X5Nyq5D-&<9g?>WMG&-LXB+Rr$vYYyY~Hwp*iM`lWGEBACkLr
>4mQ^u?~nJ1PA}PzsG=!ZfvNMhj}-4yQ6I19oqP7GS+96E_WKL3Zb2ygWDH!);DAWhV&7FwDA<{3izDK5KSeP``P+Sw4)JdBmdL)kKI&ZD@hRk>vM!NYT3bI
&A%TQV&&?DT6_OXi&Q*xE3w-jQpo+M)hqSo(Saa_qx=V(P4?M2>vkXHZh3DO6l&rc$)1n*g|aaa7!Pe9)Cd51miL^}@7Lm7qD39;inZAd?_`UR9r4VP7aX6R
d-?m`Kpo6^W<d1_UO8X#6WNC5CLj#b86ZKj9g<&ulH`ceMzgE(hK|SPXR458*D7Knjm;SA3->UgZnzA?vM8KmPmq4{Z&%dWw>13f0!Yw!J`<F3%{8H;$-M3C
g?Bx>s5OLN-7~|olMG)|c=0_0A#7<b(UV^)auVgfZj7U-tNRwvh~E-yGs$6NE6H6z`J`*_Z#yCP=j>nNoqigA95a#Zy}RUxTgk^?4RVf~hZ<;Gu@;8J%Rh|9
H2@N#psp}?aT$3*=TgUeVutS$ldET%5Jes2*;)AmSnOTQZg_#$!P&6pC&y!SgraOoS%Gp*F+f7YVWSKS!V8acPJG?DS-`F^A0PSFVC;!p%PidCYl`i^pig~f
)5|LlvUyR&`5w&NNsZt<0VJHdS^sHJbbt2>+l4RZ`qfJyv8@`*{=f`V%l@74z~=Vmx_UkPqqHgVHDzT7RsBlwUI8o_6womn80%6O1H+saNl~@#1RFLGUY~^@
T4|^Ut_6@wc>?jLgX`}HY<n7B&t0~UDo!O?T~0dZ1$lr3Z(B`8u&+evy!qg{kI@*?;^pHOg|Z$Sl_h*?gzKTx@lXvXBR#uFb6S0)?P@g?eyqy3@c>B3DKK=0
O0Q`#v+XNRA^TA$){O8Os)^2{J}Or;zZjV%#e%uqvMKh<`-i4`EylRf9MtudLV$$HL*w8v4;;e6rlBe@gn@l8FZG6Aj4{9xcW@)GIUQ`DMMhh9xePVOh-TNZ
kU@(7r+$Vz3y=uz#az?Ccd62U(&eIh<H*BqKjlP;djt{~9g~-8Y(6C4YSD$1K2-R{JLUP|*za>EeKfc~021}j4rg)$r#<f`5ms22rgt=%_(~%0{i4r^*D+`p
JFkOzRw}y;V`s@xHrA7GdgpM*J~0O^^tZ&BVi6la8+AR+H*kc(IBVq01xYVBOw3WgYMnANbBCtsQACY1dfpc=Z6`)tU3a--%u>M60Z20U{Bzq2q69&EG<wJl
*Q9@ztU_NVh%HYPG~$wcY<xB)6c?)HOa+vmn`{pdMT$=Z{eQM20FpWLXNK|9sF|1lP$4ySahY0V$H9dUP?!xKy#$M_A>Tj(M+O*elL&#0Q9uH+y?w6)$3$W~
K#DriYx|pM_pv#U4&RH9NV<E`?n*0=&u;3oU+n}B-wShRG@M+=4xcVC2)IaE!nY+m3UOWlq;CCq(250}l@`(bn=mu5F!NV2dT{UreNm#YOlGveo7pi*O?3!5
i&-81I*&hN@vJZ*+#CVSxAe)ez7WEgK1kEfHgx*SU~j9U<v&{qPf_CqO!wzQFe264Lf<oXspFXc@ZEnbneBvy-N{4+Aj{=CM%JjvVCxzgFvjMBjL68Qmhl}p
NRA3yma{Sq5&r-WXlukyuecc$S1L?hTqhqdmOg|6<l$Qa7ZF9GUfRPpFK$1{A(QiI3aw3oLuWSlWbKb1>U&GP3FK~NnY7mi$O;ltDBbpfT;ZMHk{y^!h{V;}
_;)Z^s4**y;7Ek|uQeyz{lj;w51+?10%X&)#;}OZ4M8KbGd>RA>|`&I7e7tX`~PX_=9h(a1ku0j!i#>*=#6q_fx2lS$)?Z>E8*bV&)?vSP~7#wJ57HWXcb(R
>t`5~3M2O>Xkfo7h#<4O@+D8Z)XQG&dt(AcUhrRnTZ69F<twYYkTa{r7j!DQVD6KAialzd!uMq&YW|*D!C(^r1%;Dl%U7&|?~m`&X?79neV8lBfeY!u&a#yJ
Nyq(Yx+^=jX-~w&v<I@+k2hc^izC(3<Dr%fpkO58Uqj_oV>go}&-5J~`gjHzONSTjYn0~lE7}J?(F1E67)}GJRew`U%E@@a9#yJv*Qg1t04R7y^LSw;DEQ+T
-3t0Y^jQC-<#b{1^B<u{A>)zo3QZKn7PM+?7P+qFW8y*jCJ!gI<=l93XmH;YGR=+z>M=fIICtbhv^V$jJ(J~!!RbZ-Uui&=WQS!21L<bK3G-T6x6F2|HZe>_
ql1QSke@Pu!pIDnz_Co0SxKg1MdCq42IQ7JjiQibuue`%+UNe`V>Ovev{K#%)p)L!6`k(XDahue9NvlrQ1}~P(m31fLJBCx=HYmwfOHDOwW<ov;%0j<MnQyp
I5n;NcWP?X9+2M8&AAmIoYEpz`%>E(07coJR#)U9NghBjnHHfk3jYmRD9*yIGgP<T9>Nv)7Z1OQj3j;Z_NqQT!$tzcz9;HAI6;UF3I3a6$3WL&uC*uhzL-K9
7eMS3uay6tHH&Q69TwOel*tqjzH-BiZe4AO<tk(!R7GjZ&fh{4<5B@ol0^7X<ZS6gjNWT=sn&eiFg%C~-QO;CZcLP>l3>#pi*(FhI+C^0di{GfZJMnaXk{pq
o4=9)lwrufA9gQ5Yt*g$`3Xk7i_izpK{Q4wB+kJ7cy7e1I)rC+397Kx^JXYw0-Pv_Plip>^%H&#Km~=`zaKqS2-Mz8kGsr6>D>iXGw=z5kZI}gYT^NqbYp5o
mSLz`YE5NHnhu@T5~B^)={0AB2;Wpa;0AQjHE*GAFyL0M?eC3X5@MfbdHH~t(TCF3rdR_Uhv#v#Y9algw(3ZTh9`Z`5BCXNJPQDIPFP(>A7QM9C@qSo9}oJR
x&OLkWGs9OIM5PSG;N2ET4nDDq^Uwi?!Q=8*<FlDvRlxjsHg?dEHW=R1Qz8Q{A(%|v%6*T6)wk$5oDc05~>PubXor&yX*n_WY)0if~s7eg2{x(yX41A_GzyG
I=>G^oebN(av3hm{WnhS!xjPBhbz$tXUx60Uj(Iwys?#yHT>mJ7|&i%`(!{82iOIzujE<`5$Ko$7_VPC!v;C!AEEb?XoNUD1-Mnhb_=7gCqzX!8{AEy$!9ot
LVEo(=Ne;xy32%6HNJFpc}`>e|JGj<!HIuq%<q>JZ`HHnaM#Hpo(d+NWKzMDSgX<;$X$q8DMQ{L)EZECLP==im<2OF*mLfyZGZ)V$o{uLoPAWiJ){S9AWT_B
q*nGXgG@z?_OVX|W5jh%PQl43A-Ub%fV_M|$(Y4YAaR{oWF8X==!CuI;HHb9KlixdxT(*PCd9zYy^5>@-A+wKZTy!5xusXa=#-dSRgibp1mizkK~O@b&NJ2u
dm#WlU%y9*uH)Tzl-!yJF9J>%#IG<jRUFYMo7-(ADUI+Ugq$s}h@BcDBD+XAV|cF3N?MO)nzQ<*9KihdWSq}Wzr4A36s~EJKPQ6MRv-;noDmqdREE$8q&K`g
D|$oo{y=Dh(~3ufEbl4t!}DOhC;o4%f=mmSB~eQ=0s{E7J~0p4=c*%sj~rL09c<wWthtU^cpE*y#^1pspR+i6FXCI{V^{_h?z;gNL|FI{^r#sWPL?m}O(31~
`jSSAndqz`;!Cxw&uEZ=-FSPlAO<%s)qsj72iEKk6e>la*R1^vU_qe+`qNyHF81O65L}|Hq=nnQ5W??U5*i3)zD^xe8_yNh9q*8wjqCVyG`#LjiBMLdQ@rD<
V?uvhFpQyio<GLvdotXJ@Eh;}P&UmWhjjr8s_<LHKUN%9Q{lmYBFEEg6iL3kz`6COS*$!~FR4bw02Vv|ZN-_#%{b)vQ6K50USrk$%3r0LAIm=wrA5&g@1IGX
$-o6d$Yn%oP4+U};?FabQILBYOlN?Fw3yxyz@I_#8Df`YQG2m<Wuy~~gVM}rI5^=Qh2x&#EwVw|n5evjs+H)=W4A$vezKjx2o^5@Sm-BtBg2LU{2EnT2Fx)a
-(N9dK}+!Wz`a_)Jq81!S9W2*$Drbv3<-Q8dbicwRaT}<QO>?v^8gEP=6VN<X`1*`X^#&-o@v8oYY|b8nHi6dP$pqQzxcF#7FXG9qdu{GP1W`Y?+?1aC-&AE
mkKD%w?zTL*S$*iWG$@8?J#iz%cWxzY3{4$Cm16F^>Vl)63LL_om6-gsX(DUPTmqkh44e^GQITWW(Qa-))`xJC`vm+Ew1udVmxW!I>qJ=e8mFN%QD3~h*9m;
wh$XhThNl%?5|zlrU@dnJ(dT)GbBrZB?|hZMZE-e(5)p&HP+McaQ$fvx|I5>`W)U5o2Qp0`_N=`9dd%R%Nm?ttG2XT=zR2Y(jay-6JTkpCIXa8H?XsBww-JG
ZWmp%L@l+3C7}KZG~6l$CkQwtMw`MSj9S;+qCYl)g+Z1>7f&Y<6wU%HPySh;i}EAA@U}Xxnw0oat>IwpxL#C08fGj~AQs1kC#Q1ZhXBX&PJGRLdkLRLpPw=q
C674-?6*~DbOfc<>u(=n+0hC2ak+klJ5dxiGaz566YUiopZ2@<FveIcf(X5Tf5ZB`L0K@W&(sFHq2~u!t87})^duFrViM}vanFz2I5Syddl)aQUkv)alDrUn
e1UYf_>yfksJmxhbpH4lkS7+_9!+m902@;-8d|*gNrH<6<qn34mT+Q6+lOA{(d)2h4bpvFpQDW1l5O($T_6E7fprB-%plp^q*RP(p&DSjf$_|D5-kpc7^fa>
W0T(HKx_O}8yE*EH(PCP{}zV#WJIL3H5EGeLBPVkZ|Acl5*UDg;`AH?>}TCpne|$BHxDYN5-GB9&jrKhhoU3-&h_yW^4HxFWzKH0pta{^HB%Z$tvYC}!XH^Z
=Gv(q5;&j}PGEH-L(Op6`-z;Fs=Ig`-@I-&NVHH!D+_*(dA4Q6bdCyc_)rlz%4cg#*~y)4Bo^++{xUbgb%X!$m;uU3&!ARr%#t$a+-@x1{VgggpBV>m|7gI<
8S=YD!NPnD5{}To>7%<&g=@~H##fto5E(`m0E3uj50+Au(Hn{Mr}v%zsc$l2<<idEsCGjhw324{N9kNJXuM9UA-dQpw7Zn}HXo^&`r`|q&V3DlLD|%)^UwGU
30G36^a3yO)fUg|WYFFYZ#_fWg}LM=Zh&qFGZkYT<}CUREwF)%I9NeS|8n7i;=q4nFd6#sJByTn^l2f`n=H4j^Y&5ZlIg|=$KRt)bxN?Jed;%Cg2zYgSO_9+
m*jK@J)!QR{Tk8TIsgpbWdl>s>Idu0#oW5<mY)yzu7A@BHK)Qdel9>!1vkHxNM-?y?iSu%>9Vs>DZ}l$QYEjR^HQ4yz>qZ@Vqj@qUMOk7y?QrRX|br&n8j)V
Ma){(Z+|k0Fi}%lEcJXNVd>cBSjlHZz`Y3kkh1(L*S7%}Mw}roYc?%h;r*9+-&34~k}__W)GBCQyEj<qs<U-gCzuR3&3R>QR+XatK+t}pxNT&xgwUWA8NxS)
@8o?CK$f|AwWyd@fiNbKcW{MJZ%tPE=!r{|aZ-)eH#u6lt5xf>#&PZo&Y~Kyoi`|yOziq+1;8jerdaZn#=w?sDzbWZ4A2y@n=QUfhh?$#@?nfj=KL?H+X2Y9
>^4PSHam9po3@Es<^h@<uK(%)7%M`ED{r%$LvjW2)Z|c-a(ylneG(j9@!k)?upR#3pbf#f^T~|se9tP*;gqbq{|}thI`Hyug;xM3>i0)l{kZ+<Br)gkt{x#7
fxWjdXD%mX<t$;&_hdGw)^-?M%G7{o!;=UV*w2Cb5ACxN*^Ko?1o0cw4*Rl3Itb>*M-Xm)raI_i2YpJ?43?D2Pbm11R{COz|4^#^tyo}Ly!Kg-Sr8iDsaJp`
m$C%%8-RH%oQ0{w*Xfo=8}_J;-XHR$3>@**r_5-#*i2vNHCpGp*c4HBy7ygQk)jSb9l0d$%<bDDa2(eFSOH?b)xv!_K~fH^%5sm)A@rjW@dbCrHk40FAx>BJ
-yCDb-os#aQ=!a$KT*pn7-Rx(Z#%Cv1sW94DJS+99hQYOgkLgwlv*Z#t)y%Xh=^m6(zf4Dr5Gko6<(n<ur7hDPc^wi7ERkq^IB;@YbR|{&m=DZleE8cRusGF
q2VDPbA7yCcVuD~QT9L8SL;_uxyi>5LsL{}8s4FBh;wRDsH4rVgRFI_!8oBXm;x{Z=b7q13WOa(E{by8c6i*NjtU^Lh<)wHb_QZl&5INeciZVsc2-e2ZwXyc
28f#2s~qCh1#G1l0OlX-@pv}MdwMSM7OMXm7rlRy&3FSs<;b&;wo%aK`*{ivFB*kBLqV~VxrL$PE&GEdG(WG-kD~>ERS>CAnEQOq9De_qBAIpc2{5=C^|Em3
ux_DMcx@oq>XNY%EuWmD18orp(s@5r6PVStpWu4k+XZ0T6-OWHx<(2^AN;$8j88Dx;YL+2*41?pPsRo>4x2F3<qj7amG@JU>Rcj|$NLiTv;|h9H-9a7=x-cv
y7rNn*v<x_YwDpztVRjjMZ)PuG58rD)6u>AmBwJD>|Z_}VJ=-SN!w`$U2BLO09VBIn2^N{zyo5*&>Jxie0qGRhtver%s)EJ>dLsdp~|}IT>eQg8%t+*@?;&7
P|Wj-q+LlUnPeAju?NKv)|-E0E?}U4=`t~sbGO-n549u4lMah#9@I!rk&yX|&p&jpW^E^)6yS^!Xw>>|h36wJ3)D>NhQN^hQL~f&*SaRU)0)8SbBs}GoW?%+
%7)2_{37M+(nz8VpTBfMLtqym2jz=AU`ua>KUVa)!H7*gbb7HRjR*eMgNEpIiuW2P3K32gi0xsp?8~oVLY&)2FOvN|@_E=F>h$*$mNT|cOW_q3_CG`QGE7ju
!e<sh?g1L)XJ;4DkL<Wmj&-x)KI3J?f~~GL9umtSqj9nr_>(2J9=&P|Vp{QD^IQ6uovR;YDGBCvA1Euqq%hwa6l3g4A`M&N%QLE*-RsCslF6)#bwHJjQeZ=S
hR{n1DV?qFi~$kjl(L^QEMKfYUSn{o=<s~<Tn(VXw29~X#CWG;qZ!R#vfX4f59Yj;+r~!%$Gz{Hgv=9p<d+x0i=g2UOWecy<-?Qab(W_-1k$s3!vGpwH9;fh
l*+;^xdTi20THOcS@}<1O7)l)Kdce#-`g2>oyf?~lb-$Bz=7a$h=j&uHg;6i-p^#uc7TSw9KXL!My3QZucI0ECquJy*hW!;+_T@a(gB}oZ|F01ARTf&cBHvH
1N$75Yj^`^&uGqqZ~k3+1<+7utXLB6v!NG@KnS8zxDQT!pg&Dtq9woxiIP0{HfdK%ZvJXXqi1cBxIekAJi=~t;jKA|!tqR!!hUOn3){TrW-)F4>2+i0v&Amp
8FvA2F_`@}Ufuu&R(5*73!VG{v2j!PFPkV@;S)_7nw(U3+Z)MqZGeW~oqiwn*5{6Q$qI<D;J^E6feEyRyKM88Yfee<k`{|bR~No=nSLD8L}Z<mZ?f(-zcF#B
^^*cB9-#3L{Him1cWq@*j1MLC*psm^RepGj1Eup;lDaZgjt7A#mM4{D|AZzPRQ|cbQ*dEc`bh33GGR+K2GGcgt}eAjg*Q4w{+yYs6P|LaPrOCtxDY;XjHyHO
mGl{VvLi^4m&LLZxPf%}#&^2KH;L|T<zh-8aNk;F79Do^w?jCbbUGTuYbt{kd-TB7tESG-gMiF+Mf;RO-AhE*$ws&(<MMnHr(@_>&Zx2I_*s51A3y_Nn_><3
v&k1b5kmT2t>uElTyQQ3CvEEz)bxi^M#%{4G@bYQB)=Fvhz2Fb)D%qz8yZ&B>OYRV19UBnwI9g|(g32u&GpT{?o+$!iLtv?8t{H_Cb8wS><|!mP;a{DJ;ZXA
rU4f+^7H_$fG`%iX9M!aZ{6xRI_Q^lXsL2d)U)WQS7dU%N$Iwf1|i?o&<Nf!6RzC@3ahPERDxg#wV%cyl@mc;5nKf?Ew_|)`>nY_NNrf#5HtoFO8f69r8Gex
VFT2yAFum@LcGq~en3^SJ%!yLz<s<V*Wz7foWAtr2+TAOJaht+vM|8|owk9rphDwxQ7uO)Hj06sp#7n44wThpb>$+5H@Ggzt+^?H-)&vdZ;-~W#pZg>Ekgy<
zCSRm#z?olvj67XkV92BY;;xJZ+vNX7lb;=WE4ghEf=R^)9ZH5o(Xx4(h&OUK>hy4yeS(zxyW(a$2vw_jdaXC`3rS`>+tlapxP1LvyDO*iTLo);E+uTbTr|H
mqqN*s%>^_wWI@_dLdBU(aL6!@PYVqm1njE5jR|jT3M%efa`>YX#TJ+zk%>!lA7mlMKp+=o~jlY(;u)UC(oomrXS@8hg`kd>{%Tj)d*~#Y^q_cg4}D<aKV^Z
IS{_D^NpS573<%&%r~6`8&`o-^O`k!qAvMk$?wb}5yt%j4f*+q9H27pAHn=2xlLMN&iGesy>AU{BC^%%n{$VyFIHr*M><yy>Zf0WtwT!BtmTc?tGK6t`N?Q?
tj!z@Z&c>1tX<3d*9p@tUq|bJAXu^CqpkS*_I~qrU@WyRU}{ro;(GLAuw&NUC^fXlR5!xMmZFHCz9G|5nN%p50ofHD`6RQW6`G0jh<AFTTQ&a9B&lJLh(M=2
AQtcwvHHqQE+AMBABHtG4p#cuF>#bd(qwF}Qv*<@3xqM=+DLwN8R|cBOzu{RBL5L1{f^6(PLkYE{PykO<cJz>{q(;aWtY!2Wv54lh2PB77qvDBRDDg)YX3Sc
m!%P2A#=A@<4fg2R~aY%^%MBnKYtw(;T@C?xDTu1FsjinLNdwP1Usn~_M}n%f=86hq>hjuH-%t0X)*SSObpphU_Bf`orD%S%NCgO^pTm&jcym_e*n0THJeWZ
UhYA2E_q)qO-iyC(tnD>7KM|{`A|+={$p^(rwJ7{=*k~z5-G&&A9(jU0XaqUKcXT>eN;OvD4;VQ_^BGXfG-%!Dr#yRg^049Menvn;sZivKA+mtDyZ3?-V7}D
P$*I)bWfH(K}S`aR=Ab;e_WEe2-xHWzkNHwUq6w&CnA<R)6$a&<S^{f<4v05bJ{_VkDYhhT-XQ@by{8@bdmhzO$Ig*&f#NvC7=Ye&!W>Eu3dA$eet-QBk#z}
wl{EkpA6wEY)Wf|&Xo!)RN_|MuLpPS+D)@8<)?Cii}RIWdNyF&tbm79?B~BOzrIH4V*&Sbz}l7GuW(HNj$2*vX?*s1oB2;BMg%?Hg57ogR@({}6+RpQwbqqK
MJu%tnicXVco})-wImLf17>Ue_PoH><Sz6`DWPB^U;;XM;^{dM6t$>r{p*B2A{@X#*J=FQB3C6*%N`CB@+ygE0<M<ICbv}a#OE4(Ag|xgp|cK9F=~@c^DlmN
NH<GREEo63eF>i~t)dVmnCp|ISZ+9;VM`xUp&fgZ`Vf$Y-BKx<KGUOSNF4#Rz@q>-=<fo^OyryZNds+xGHv(5Z18r0<guyF8vDKd$Kuxa&!_ANsvF;2LYyp*
ASUfL9H#3O^V@ZDWS!;<q_Zi`?|}~F)e>dAVj4w=mQat*P5ahFLOJ~$wn4&1y?ausOY{T;BUsNopR7$qp{dGvkC!}40#kSm@zsC7mecl400lGx=#o+FaSI=T
h;4=$9ZE3m^*KDE_bmqvVjM5sMRLSE5W#VKl0QXG7JbqBIiE0gM=;f0k9ZnNFoxm)1*Q{d6ejM6lLBU-@}JpxD+Iv_*BC8m%<3bkOC%^4T&3?xc-VPJ_QF4j
MMvYpP1Pjn6LY^hj}zNw+`0h;cW&a9MJOzUZkM}3_x2UueFrK+<9IO=SNqC7t<yV`+s4<-zauZTxukK~4Hk!$qbb<w<Sz7t5bl`&U3?F8g2=%J07GEHFhvul
7x{+Pj!!*XG>p7fjWAw+<lT0X{|r`zn`{Cym`w*gHRma^E)4e&ME^AyWL?$zu89W&bjAms{Z`D^Bv*#VB|_wWE7My0z79SMk;qkJg<@8bn|b6iciatB!22-S
cUe6?A&ReDdg`&5bW^SpFk<{$?t7sVe$}Gic$h{8S;+ty^s-~Z{y1Qb(afFsV+h37Hm~<gw?Z7*cGC_^VT`Zu6gggt&8~(-A|XaMG%xG5$QRH+V#h{Oj&^11
g`od7AB*Fza0A87%c`ZRoRP(W^dm4VIv~2nP;5qarQNt!?VoJc^~r%nJYtDh0<#fWRxO}GL+<JP&La9!FbJ%23Um3qJM9HQyX~<Q)RI0r<bB!XkCQadxxyY8
X0TMk!HD$GTA(iF?s$-PJAL<+_a2~O4Le1q`Z+LurI4Zfd3u$Vzd<l~i*!eJC8Ao}!En4L`&_~zFJ;w8VD=hAj0p-ZwS85Z;L%KwIA~y690L~UtP6y8EP<@4
jx>H1y^M()su8?+SK4|>z$(jXUPN!4B|Hu)#k$`m3lq;Se2F&tJ=rPd0EE^vQ7ppUvjFKs=6ix4Jn_*1<i@hJ(DYc%YO|H^HRmIB<)kP@u*fUcQ-J>NkTqb=
+9NBrHsc)}+~D_bSu;6`t$eQ4ZMe7Tg))CY1%lHkI!B1GifeQx;=B6xX&A+3qC5;Iy7HXN7KdiF+FZu|kCu(SKfX&KDPEcw7t=Bj6@JCBnH_RzGBdI*fC}=?
$b(-_<^w;y2Km_Ue_I>8YFmk_Wy0As78MWUL^%(v-g@jW;)@-SyzrxpX8WJ^m+DxEkb1*wi|WpvUI8jh3_sEYPtSVPpR@M(g!XRLJjU_537i{D*B7s;vHDyo
U#q+qK<05#8*f^qbMviLK0c?;KV@Ih7(r4iLn+~a&IEuVr|e_99CmC5;>R!HGzt)bqAAL6Iwq!GugjyFK?9V_2&=Zfme%%lg)l=;kR^ruH^Vb?u<rt9ZTzHh
sf@ojx<UHhjdB7v4b-9)uh<4iE~ea-;mwk%$@1q6ub3UTv^c`ZxO3LD59oUn1h^HM24a$7L?^?LWob{tXd=%4W&%1O9r{)@NV%LTGWx>*+$J+Uf@hB!v78Id
4o@OaEl=2CzcW=yTUqV(@ZXmgMIbO2m`FNhaf+H2Be6)Oj7Kd4I?(u3-hbw|RE91p_|*@jK86{RtCe!*W%l2$;}8)l&vN|;8K0_Qv9m8!lyr$8Q)`;Tf@9ga
^a#;)oD&*WM}z<F;PeQI0lQpJp!-mz&kO&8IVpMwsc7Ac&)u0)V{{qBQwJUk<jJ3DsHCwFx$yPg7ESp)e^3EB$ajw9DHY~a`QGSGmxkpK@3z?y1Djt_^*8Xx
G1VEU&B^g@jlgEmZHkZ`-F-7u^X%@SO)o$e!Mm+eNyOMusdCt`a{)4g=x2@p-Vg+?*jPfa&jIsOkS#edSE$<ew1_1TaV99=uMiw^PV6OWI)yL9$E5L4Xbe^$
#80*uQ=iis(kXYJm@K(qJW`(f9_azA0Ug!#|5}gjX+*I2_5M6Zzjr9~wn~L=DJZiQuv21bUoF`k`{@p<_Z+q$!Wf_FvtSf+rdN1zL=Vwo%#nnG@LdAW$4Jj%
|JlRs`r{r;VM<FHHPbtSombAIv6KuZTWukrvGoNlUT$ldZm~a!`t9YN>Uk-|oc%|gl3-r^hCYb;_ec+Ui}m4v#C{C7%wzloxb5$?oVJ_T7<vi{6WHIGu#Gv-
R^Tx&fxGIYU8X6ymm^^jj`Ax}2cwZ(P8_iPAHcb3fD#*tW9+)Lj`S0QAHFPk;tcmOs?IZOw)H~Zbi)+|5vCYC@VM@Ayy#xL(`wbvWv<$3j03B$(%PC`d-zs_
5Kf!lBfY@fBuNj)Y5`F~xI;%FUaT$?IbAeHWfM4BI?hLIetEd6nDU)$%#kn~JzgQE;tw)3JwsJRd%HXjAp}13KMwp!5rNKxK;!r<EiueECJ&PBI!y$6k1&Af
DdHl3t>V#S6UVcDsu{0bt?t+FTVVWKW1Xt}!7XqHhrL1P8O(k*6gW*_IA#64(hK9Fwf~xgj<C7;7NnQRDD`Gi*f9c5J!VDe;m9;<TzcyVDWnsri)_WLlM%`t
6v^t5Z!&cndWR)j=t1Q^n{3noXd&3EU)t8A?bDzTRuJg4-+Dw|2=LK{F~uKwv^1vhXRu`5q@S_DEefrm@)+0FRpx500uf4%PB-t739poWMHl!0wCHZpASi3M
vUVt83{!@?A08JMoAwtxgjOuG8H-sH5iz2SnxHp|7QrP+IOf!fu^8zMbR`=&-DjP2Mkwvo-ExpY0i6qp^(T#-wGCJW1(I#|-0|@Uh^&5Y2Hx1<rnLsEf@Agn
YEaexI&NDJ7R&e|-8dzMZ~DOf-NX=W`lwQ<h~3iVDf7M3JHt}efHhK9OQ>LC+Zd``@IxTKQuY+KXE)&0T5|OitITutmoo_A(G32y&nPvMNOrTd8Ofo1{gMQq
&k=*8u(jj&iZF<aSWE4X@Y-S=vdRAaQyeG?Gc=*}Mn$sUmB!UaG*x#b11oZ~UOAr`c2)Gl&gzP8^0HR)ebpa14X(97>NII^>EAPbkUm-(mkM^)KcazZ|KNQd
Gs|sYM*ZDgNnh65GW=H)J#s{@QQ4a0jJs1X?TC9}QMKXmMj4c#EyZF{)r`@Sxn|M_sKI#l+j}AZjGG%4^#Gz4s?3tb2aZKTRIpX_%gK))4Kwt>Bp0Eln*Gfw
HgzVQM7RQ_z>4gMX?|GNe%JT6|De?I3{WGn#?<wRzSQlMK+rKXMuw!0lzKONAhL3=OZf)gD|Zqk#AvY4qh_O&%e9RaO3V!YR*<xjO`qp9x)yLQwycB8g9iOw
v)*;uajCu2ssj7j`-)s?g;)YCXI-=-x)LQ-D@iC$ZszBPB#(vRvOsYFzSCszc#r98ihhu6fO2?Sb>o*P!PzVDJ<|_THJ#Q?sSQ%>GFn>{u5*Dvv6FgSUYQIA
&BFA%ce;P~7N+b;ZhMg=>SAd?{kIKf9maFl!f)Z%m}Z$|*=Brqcqr@d9T6xa_Hz`_0Cw6LzH)?#gihp)=|6@Cf?aUh5TD@%x?ut|VHJp$CZCBQyw@9L?;RiX
3{3j*K={OFCEOWYdQRCBXeodm9F4yHLa%-~zeif8eBrn%6;+QCC;g97DYPDK&Y#&YKTx6F3>h{JA;P<o8iedbu4vc69iJ&0waWQPMm&bRez%<T1A0^`AKK0d
tbti6ygxZ^K~PieNlo&V_0pNSnkT{bl^#VC#aD|CihrSqDFM^oI(#w_cBT`B<=U@cMAY^mD@&V~h24Db3;;uVzSAjWA-}W4kswz{OSWU5wdSVIsrd`r2@gaA
yOdhwr(pbv9Q;CZ%gq$Gt~5c=8Q`M~`)&NQK0W2=i9!!t^nm~d=v)+3T<Ih^KO66KgQhdv6*3L4BNgMY1HC_T73+m;m}ss`w(-9GFzkSQ1b)wt5SkL)RnN*<
3g__7xr6V#G!+RU0fSB9duRa0hUg4x;2+eeX?cS8Dp}m^xm;)n0#2r*<V+{-q(8-cLdn3Zi13kxFNPtFdN_ecKjl?mu+l9>uv?PhjL0V!gPqJTKoPODpbJ~@
t?$eN7<X}n5~4kA8jf_DLYUu6_lw-s2YtQ-#T9-@;mL=4Mx3_k6u4>LAE1?yU^(rnP)bqw$E&b>1D;wyk+pxwN$mVQOBn~*&%Y$7!<Vu{_j_Y7lLSnbw8}zu
zqZ#>WVOrgLp(CBS8SgA@AF)HHb*-AE5E|DiYB0N;a->@A$Grq#DLZD>i<MLs8o_d_k|{r@A^p)9kv-6ZYA*2!ii+w1U#OGS9oEs$8O&87kHB{Y}m%N3`JKZ
H-$U$MmZZ0DtV)Lsx+d)0-X<niL<^cjv?|DHE&<Dna3!>I*6Za>yY&jRGP=H2|O>(RNZyp`izRs0zZT<hNp%JIC+r9M|(W-xEk*j_#I2jmUrMvNPaJg!Po4l
lvyZVX2hy|x%R7`FKn|!{bLQ`0aaGHDYVb6ej`VV&1|U0aBE5!-WBYmWJ_JA$@!-XHxaY2p-F;!7Zaw{)$a{xqMeQZoSfKWA*A*x(Rb>2c;pWO|2g(hg*Ykc
WDHKBI5>n34myI;fXh`TDVGYiw6<Ph4W>%M4sq}6B^Rx7-?2V}O7jQM6pcRBrB7syyg6C=Dh7I~ijC->+i>co-+lt-wU3>EEEy%^%aB@}wPUy3_Bt-TRBoIw
f8x!dpVA@6q=V>{iT<NuKj`>-X$ZJ`S#e{AAJ0jvgj3|oFtm(>-dZJ`-~}w4k09^p8g{U%=t7L{ut^@zYsM)cVWTA?#Oi7AqNI!WH2>ZnV(KF_scUAA01oI}
96Wk{8w(5#x2iKy^`3wLkM^wp<D7ME%<D~yeQ#m?>=tz>4`+cO3uKi?`Mx^kwe>K;kF0oECUMegxsr!4Y7vq0p%P2;duj+dQFyLq9bKc56SKBg+||+?-j)8i
Vn*Yb3us_yd62U%_-v<|7*(7y2yU36df&XaK&a&@M+diP2?lYeif*hq56UZ2FAh+}so#0;(m~3{cW%UypiNd&8ulRinOn`U%KlSNl~TI{f9cJXucv)EL2YMO
kHBZ~x6qfJM%iBw?5G+^SC%gF94?pHy@GK-RkfN+>pIzzh2@6-K&ex5j91J6`LIf`W|=rJu}t$3o${Zye@ie&K>n0qyXzZBkJ`=b;E(D(<-h8r=7{Je@^vP#
j<v49;epO2KyXqeQ1#ILIK~PE%Ku<nrS3I<j#4&dJ<I6?smJP>nTTk64RDV0|DDwS<%z7?<b+fH&WT(-h)jsb)(Ko<D~#htc}ylQ^1U?-;SKGdbpTXxoe<ts
NZG@#_8$lL)Sd^o1YkICY}>YN+qP{qX>8lJZQHhO+i1i6b^n3;dS*`694$$WfvM4Wan9|2X~b0y{2vhIYg@_b%Gl7^wAaTQFv<hB*j~-3^GP(vrXh^M8?&(A
a5fuNe*d~q2D2gFn(il|7sTU1jLN@7D*Wp|Dq*p9%xwwhAQ$uQ&wnLSVp2Te^hQ$XfT7v@rSQ<d)ZH;`K5$q>jX8?%$zoRIw3GGz>*9%y_~gE@a`Uf??}6_w
QcR*`=BLZ1umT=mpgDrYx!A*LX;Ml$Z{Ph3j{@-tYM5}Csd8|MUcMB@>;}><jYVN`T#^3X_Vur;0cJ){a&pN8gvk<EG@)vqSuVHWuk5!+l696Gce)==a@YM!
fizF!_zm2<FpWc>N8+J?<4@bo(z(gSc_f44b6=s?A2xG-c%Z8>U~n0)-K_KWq-GD?!!Lc6{81VvUsAb1nf~Tz5*bvO_iqn9tBp{?dMvHO;nOCj&a5gh^pZ(t
;LB-r--51II~EWJLXA%j|Nk%vu*FFo@B#|cKoHjP$zGDPDDp@ea&cM1^+H$v>Vzg2X%KIB#j(30VhI%x@$&SIm1bd%c3ln*k`nn5u%22L#hD(c_!lpRp?_tF
HW)H4EG#+BRD5a935-+yF(;Hby~?WL&!wy>ghOpp%$4ttc5sNX-MX47rQDoZ1RJhzBMkld8G>4*$WKZ$=I;WNby+G92>+GQ2~v3EQ80tS$d0I*MbXUkYi{2z
F91g@66$+gqR|?t<-S()$8n#-jk^~OjjkH(1Vg{8=p7jpi2hZIS!<d@QLDxJy?|0K`yV#u5k<hCKheev?xmTuf3{jR{fc+G@MM9r5SfgKMv`Fz%xhnJ>JE!v
!HwrK&d*v4%H7-kv`cGXM+lZ-gUK^1#`T-{gmdlRAGueO06u7_zbq$n^YyzDOGO9RucQPRY+>e-76VT#=Yv|-_9}iGH1tnF)&4~_<b|vCz^}a8Z9oGVgt;O!
;p!eed-h*08mFRv-#7o$#z6>9V>n_Dg4-r#_4j5!e`_CGan{#5Ea2Zv<iu2l%=YJBm-R*O$q_SH@6$+cWyKj|Ut?Xd*e(ztWnu=5FjZ%oG_q}0qXCd1fvzP1
C*4gr8GT_<KK+3A?2%}(M;m+|n*D)Wk6&DOJTZ&zmTnM{y4+IUiKGqPAmMHk4(Czam;Km{F^sk#reyg92e-<-HGFfF9RF$KpjMucXY}rui!H}_>;mnJDAtyf
3iy9^Gy6=efk%HyjZef9ud^rfT0u_<gKnZk8rN=|WuAz`WanuC*i#5KXF8aenM_UGUUdJpK@F&t2K3pUP+HS7WgBENnNyeYtASNMQWhgUqF;twpJp!Zb(5YL
Lmz}-vHpe}LY|Id*SyYfy-<ne^Sah?R%f=~8`x<vwhsE&hN^ZqFJb4;IQx=75xc^|GDo+K`CUF-MDN`_H)yD<dVjKqxuw%fcHPaS$JO44itOgLn_Xhb%}M>3
p$mLW6;7$QA(8aK6IJ=IjUvjFqEH$eIAMBfkFt2JP%6Dd%|RudJ*W<$H3>uD7yfEBB-(Y~@FN?D;_AVx^uYM<#i%VESmwpfkqZp04Bi#PBWd|Z9i7F0ZQ|X!
t47!A)1o?C@AMceC_>Fg^i3x-?Cb5+sx+k?z&kBa8kZ763ew)=eJX5DmC>6qp2iFO(}6Wvp(v%rgvy0~PFx4%#<t%7wf#bZF5SuUAMe>!+rauYt-N+llf#-1
Q~%<RO&7FZ^H+e!N^A|!@)^;%t&Hg`YBP9ZTVu63K}bAs{MPU{84v81(x5D*2`v&S)PHUHd%mLjJDG<tBrkdzFDqRws1Y<2qbjF@C6lnd67~IEiXCyX#cASW
O@nr)2})2*ggD5w-)hS`3B5N&%n(>Eh+r8-hp#waa{p<P-KcC{miQLSit0*YSo6-SLHy`%gE3bgi!>K_WQR%<q8BLVav+9;q~LGlR1BL<;HY@hYKkz5JSD>i
nLs*$78n$xqdTamCGP*)3f$<9(dK}17`?wUD8N@|Y&)GBBfTe-#X!RT;Gy&t(XmEbC>JOzHn}5dCmhs?RZri<N~0h=6QK|V!vGb~`NJ`&=7-OYKo$RM<LUSd
yzAfTTO0KrbSlTm;jEy)_=^HG&Ty6+mROeGC1);#1nNV_?J}r9G!jnxSB$2x3rbDpqWI$ZLD{pCvQ&YQrQmGJUxxXAnsVofOt3^SkJBTwm4!MyBE;xiMuc}j
jCZVb^^miUcHE;V*fJUCfMAfj-fudnFH8bP8j^;$i#bFgzOtp<KRMuEFFL?YOITn3Ce7tX`=pKLFZVDJIe23aq6uRLN{F82e<vIm?~p6>44;%cj6+|1Sh*bK
U@K5Kd~hgnvehvl({yd+q-;7!>-X>{X|VnXESRK*{;y5cK$YtDdO9RPR>bo?5Kh=E2x#qyPH!ow;0||9l=mV0e(Qm2h53sRc*mbWp=>kMt0i{j`uCgNbNLGt
hy`-kgCCAU&Wo71)<4a@mY$EvKxLeB`Z(;X?~K1o#hzr;*<+L_M{FX5AkEh4W@ex)Qura#m#MO1;V(FGOFIaaY96yP;g+-&`i7g_uq}{sx)gOn_<!2C55zaf
cXjQmyAdT04pgj=1ci;cTIG+bqRTH#&M$HWMM3ih8Yt?L-K9*4msec|X0iOHWR7Xf`ng4R_m)hv<#V7KxXsP4>h^z{GRO)6^jQ#+Fd_7~wX{q*sGj}+6fs)@
W`)u?r|0dEuq7U-6aeww@Os3Yp~!|o8D5p4P5+Ui8XVSx4SoB)zF1x$w{mMc=i=X_KB#4MUsM~^Yoh9*a0_g8YI<W|;Wq8{GE~{N_ptB{C9V4J=+XIyisz*h
Evj^q*3Ii2O&V-U`KxTR%g=Iwi3cQ*mr(r^7C12fX`VSZP;hhQEvYmR@ZpUJ(k?RnHfR`TaSB=-+6YJ1VUhmE+lNHEf-CN{7<Iw4By$bUAYftJ=4PZ+`>1_N
O+_C+fnHO#;BfN)Y2z&Tg}=`=V$_j!Pn2DlosAK3S?7w|8JAQni3cTkcE+fQ#A?%=S;LLpVLtbrGW;41D8pu|*;C@2ETe@MsiYUv$OzuALDrH3{%O_DBIGVL
Dz-fJaLUAAz37UhMJ_fd5*ZOfDKx2n!o0Mkd}v{?JhCQNKteg>+{HmJ29z1rya9&;dc;DTR(*trVy}eCVR7Fr|Fnu6N>M960xYoTUc&y`F!?7SQqVQ(#N<Fn
+CPDiArlv0PfBas#w#{in_`!)chc+$kM9%2MfT&(*dmJsnSa~ce%{=2zqJ*v{%KbBhj2i`3Cip{$`u&0?alDJ2JPAjNpX}2y72h$qYisvt_$luTdCQrR`9f^
OO=0uvOOZKv<<9hPLS24*CCZuNm(_O+eBiBVE@zT<l0^LZ~B**^WSe-@r+`-L)0)H5DxnQY1fxf$?0H{Aa#^(*T~JGh;mcbQ$cUtI{p|RUA`j9SWjN`j70KL
obr(H&ehx<n*TIt4%iYoA^t8${w+3|z@i&wP%MS6?&#H*zCS6AU4MQ^RDYJMe%IJE&rUsajr2;B(MQja)CQgr&yt5P(LC<`NKSeGoWXi+{&&n@OM;1}m+_@u
-+T{vnL|2DxJOwo-xn*0o23HTeVIQZ6aNq@umOt+Q6jC_#1IEgWS6x<EI8oY%M1n+>t1BrJ@(Qcr~~j(#2+U9Y0x_kW{+N?ovrQ_OqWFYj8*gFQP3=*kZFA;
wxaXc?L09?OI>*DGRS20LHLqf7EPn>YR(ONWghni5U;yQys7cIf`#l26kwom|7ozL@?<a(23NCDI;<94SBq@vOPKc{qc#HjrPQSJ{*x+9kai*qrk|08vVePH
pAMDc*pZM&i83BlqO+^}y2x$NuhFoMj1x?Oe;OQ5^z1=cC5?dPDos<b=O*F;&u|sBg8t-B>n0~`Tjc{R1S$N(4{+4QIW(S@<Tt*97)w2e92k~JI?(H$&%k|8
sDODUxh|vE|25x5zusTu0vFoQ7NW%CO>vYNLWVtu+arIwd>7+e_-ycfz1=cTFy|yUqP%2xtrOHzpc*_-iY-0~djKx=9oHF^t;KqI*NW}`*Xp<`i7tB2jH9kd
CXN+t7%>#0MffsjIG2$f_Tf7bq8uaeW}NwME_46n$!c@Ml=!{#Sc|23xxMcazC*OrpJsMq$4MeM`MmyL+giC)OKdSSd=97T=CafaN~a_k>S8_+AfFA3e_Jm)
AUMH1nIFCZmTu8i(q~0#({)OtuT%S$Cqc^T(YBYb>z=veCcUufW`qAvgNGPzo&xS$Nym9;wVmCk*e0isNxY%x*R`c<htB(%gofI7DGRskwxh~lP!gUVX_^$w
2pDbom6XcG^I%C;pCG6sGuI{}hUof#jir!HQ5iV5_t%|$I@FWVfZW~V3bzv0DYxp`YBCC2{>j;{iTwOzWBnSM%z{t*vwNQ;U32Pli6;$&ieeJpDxIj46G~Zw
U)%pR0}qZ6ooD;Ri;WiA*ppvOZ9}S`AdA~VVwfLzyz!X<nk>1Ky;lxL;uuGw4h``Q_iI}P`@d=P{TjDA&FC~pKBAHE!*WL8-v6&f$p?0jQAWcQiwsxqIoR^W
TJNRD{TUG{VH%9jcV=ej9J@ra(T8{Vykv^n5yhaq>P$O$3CnVc&O%g7i#}wcL{8-ymGSQ9L-?n)5g}1tWLp>2)v*meGv;gVL!K-AV(P3At#jFR=;u!!Y{WEr
6W^5Za(!b(L)<+Ri*RKy;<ro0wl0E)R0~%?&~0(4{))>A{J(a1<NnLXSvuaThoDCs!pSx<3~rVhszt~jCycWw`)a@4YH>OgWx-f^7af3;ziHDPiAD_`(2#j$
BK>%|zFaDDZhnhGM^Q5VPeXujoKObxE63mkJfz0?Fg>|TS+t_8mEVrc>+{UZ?`iqjJvELSyBdc4XxOnhd4a(mSQR6{Z*4UgBU>|4j&6PsYY1lg_&h*B0^LZ0
%w~n_8~uevD#u<HyWlD<m@EG)M3%kj`-iRHCrHj&?Hi7>40sw_S7g)J_f*o^6raE>v7{?PO+47ZpS;fFW#1a)m0hKuhW7v3Mi}MJT+it<XgN6L!b=(t(<`82
y0RdkzFb*NnN8Z!i+4@01z@9}<dEi%Jwi!56;sS)knmv8whwf0rvuT;xjT4rOpXJh^ndNx0VKp@>U@NY<NQ%PdRtxq5)g%7qA|)?zhc#4({XQ-dM9WkXrr{Y
OEkB=Pz*gJfE6hmbs=y5r*l0Ke2*x2SuktNcge@~|Jt4MOZKfZ%4TCqzUT<y$NLO}-g5jLR&~dXISx7)h%6!+?|}r_+1%t^1|QI=vHmRYnURJS&x<cQ1^%yz
hrg>EN_7@R{#n`o*WQ_h_bvY3cI#`Ojy>mj(&E>YSw!&eIF&;PR{gAHAm(4(lW2;*I0|*Z?o@AceFo87ddw$?{kWO0QPkjsuQ_O^TnK%s7!Li@K*3<$y^i?h
5gf`cP9?^uL=3tBCX(JVoa@X*yu>Z?zs9rV1mwRKe78@RTc&o8{X|Q}Kx9I44B89~$9QCV<poQHo^6PvW-tG*A?$BSP6UQg>yOIh(k*GNuLKi+>ewg4Y0YKr
_H-xLZKPbu6)Z|&#*g*QUiT7VOU)y5)1S9Jz@Kv%$k(h?LOzl-`RAFPBSZbuuxsD!ee8cBCCfNsVBv0$YYGO85SX-r=(XBbUF82h0N?Is1{U4QPRg2EZx)_-
kR}Zx{meWf>zOPvlS`mLQ}M!SSIF9L;Q7Bs=Bfb>GORI0aaw=%(UMKQLB2*?w>*1giDdVC#i(l=hP0lv?*PM}FvS%=L-=#bc=@OMVjh`ARX?G7TbXx-)a!DK
@u!B??Ee}gd!S?I5Lw}y98A=DNlH~CD<_g#R}lBxEs70n;N*bnByp%)D9N`X5zg2COmx&G^;QZ(x8H-9l_$OUfvyZ6lH;jiC6sR5|26JApc-i~Nv@}HPil1U
>MB}gBWES<$u05L*qpk-bfD_T>gx0w;DuD5H5PSxf0ahA9I60DbsxT61a9bL|3L~RliH}C4AIX2YhrmCmAPi~d?;043&Bwz9PiHM^YF3Sr(hJ}EUAG6?>6J)
ioTsPe1h0&!r?8bF<%$$kd2354=D7&SbI$E#G~+!b`XiuXD9#H6eVEO$5}Dd(#jbgLp(FNP_law+V%6UwU^Uv<lSX5BP`s?4Y~w&U}Q{*@S+RjM1jg7ZQ^WR
CVh}&d)1yrzWZ93aSPZbkfHx++9wuCJwHn-AIk^NO5+Ed(60ej#+JCADwgf`bKkFO`FEvQ*C)}71cQIw95iHnFp$OfK7g>m3#;~=b;|0E=O~qR(+>tEA#;tG
q6EA3j)=y$;bRs~q|Xba77sgY;L=3gAe}EgZy!J&77}<FkNoGjmd|y7$2N<0P+phR5PbLE<3P*IlyroN6y-sLCBf&n?M!iZ`p=>J(y9R9N{1!}WCXi)0o9)q
sM-{HU5&fGsNjMkkw_jmvT3vSUUw+yF?s$t>@=@IZ~{h(M+|ZESg}jv$C986ZC(zk$66t*ja}1=3cIO{$+-xUb-o^Srk<45Q&ZFXln+NSu%fC-$ocwdw(Lle
c?FdjmvJYgWP-!C!Jq?vJvyagxgL@rY{Evr$dJslm~353oY(|wUD{HVlHa6e{60r4Cr>~7<BIaLNJ=|FR$yDvqH99*d8*~~IhM__6h9#}*fa8Q)cuz~+$`uN
f#KV=QS<TOBuxQDua~o6L!*jW)U&WBxFGWl`3c$MVzSY^8<LJWu3vsVkWseYN?sb?Q+y^+5R@}}Lvy4sKBf2GC1<{(k^m_`h5I%EeploTJ8`3AZ~4q)m%ZzK
UVcx<XHg<iT)X8gsFdMz3DI3pJF@xOccV0T+yv>6B(SXS#|Kd0HdJdmM=9LC9f`@{R>T1!U03PZnlSNJ_eM%tJV=3lj<L<J3EgS_|1LJgerAol_LO8kZ$lwT
To}Cl`sl`KTQQzfV;ypDcwC1+T?XX)#}b~q!QS8_2I~WR2kqQ6%+<9HWAMA;jZ7MO%Tt+dsbb1srT9}TYv{$OKB)Z1&0#=S0e){vJ9H;PHr#7Y`;Ff&8^)UH
YZ6im5b1n1lUPT*K93uNLO|uZSKqW!(a%Ga7k<cwywtenzp}M9nwtZtA5{yvAkwooLj5OH@Zko@425J)=KPsiQzYOkE+lAyD@A+n8$Ho<$=V<kXrnp4rp#Pi
9w$Fy#^|UGN|yPDsC=V2Mo|t9(Z5<mM!-?3-RCpCSw<A|+BL_k@oi`(_`9bo%OtSTph2LtQ;Sap7lL3XVa+?|ftKL>(uxv}S!+f=-9PFzTA5yzL@}+3!<;r|
=7M}2Y(I%<OVabir3GfJ9<Z#c=GfJ0iX{+?f$A}B$<tXa6rX><T}-eBtF%&<k~ay4rZW|xQ<^Sixd~!B5t-arxCRZuav7x6CrlwrHi|Wk=zru#9LwOe)4l*r
u@X>F?re3UuWS%e7x>wt3V^=?gHr7s8467>KC;xxoNjSlDs0Ou3zSd9w<hliK{FeRKimWnfP0uPXY9E|USk!t@ifV1LkTeH_ACrkOdf<9ZS0cm&4Jq^?GJy{
Ru-qRAwHex4OKUii92sms9FrhqApqWlJhct64Bzbd}w_<CQ)Jy)B?9r-$kl~00|HbS{5&}5%GytNZFCmklN1~hL8qKLs?Cy`JwWSQA7y2|6T<%Z3~GIdhPiT
zQn$xwazsC8O2%oosaf#gYl>w^Rr{y1PQ<lD5$*YN6e@G13Z&t+R^vKTR+}7`+eyiBj;XW;EiJus(S&n0x-PYRNs;JXXh4s3-u8pW1ai7b+W5KF?8p2g=MW;
y95B1z}DYORCw@acz7b@+>IqXPU5Ue4ePeN_2ayeT{HP~gL1YRp8MRr!I70y-J$2%9DG|c)=ub~0PZgWUR>xlL*8mEzj#)io)QS8h&ZMQsV0NCUOMk9@pexJ
heAM99e7fVI%#C)$hAeJ*V3HU(gJk<asZ=h*(NxjeV|Ae1TinU(H>rZh{i{XxVBg`C`ULs9juh@04TU04Mcw5_=AjS3$t<R8XyqiFZ6C3h3{7#36e!20=5rD
xafcrC*^vZPgXGJoIKPsktuTR^o*`Jt3-btfE>n1pPkQ^xU<xF-5wtH42mT-8P-&mV2Zx<5QjbR3;<7Wq+OI{iu+rcV}(uo&njQ!HqUlB47DL$qFK*bBAPfp
|JCRhzHoSEQ#8IIFjgQ1^fbpt{SG#P>8%2c8w<*c=-JZ%f1g<|iA8h;iSX}RVn>U1OmZAgwHWn*%BJ>A!PxW5MsXxB(_N5ue7tfG<_(W1v+6UNx8@aKxpDtQ
c=v7m@Rvaa0YvVhcRp&A;OH8brlAbf#I^BR66Z<kfXZvdAa2;VReH|{acIm+#svQEJ3=RfhTJED3Q_mH#aZ;K$5d`)7Y3n(;dUhW&+z~kaKo^4E}w-ur0dGI
w`v3DOx7hMZyLWyZX|Q$mAX`Mu%#lRT~zGHrZT|okC@h!g55v{L%`FtmMQdl1B|DSy^&W!DW?yBcp$-c->u}p1$+`L_7#r!ie7lWL5hlmA>ob`%upOeS2Am(
!lj>pkjuE+%32YJSP$yN1>pLs>S<gNApz9M3dZ+I9Si5ubw6-5KbF|{0*tu~Dd(4vWyIGc7Ho6kl^~TCFAlid?VG$1ES<HVdss`tO-}|HUYZ%P)GZr}$7J-<
K5xU1vT&pExdS$Jm*qhl*{RmSl&YZJWeV_zc&iETrVJ0xT|b8r2jEpr{xSsp<(FCyFQT`=`8H|379fv+o*92rCMQU60=HV;G?v&i=xCqU6*UHA*GO34D#n`d
y(u0)_3}ceg2#bNi9se->_@Hnn<ih~<C~KsrF<7KU7&`wGW$Vp7rlhtuSQ0x9g&@$VepVMIBhJwCEGr@BwAD<*}t$JOA&ITPYYukI!$6>A*Nr8=S6GY*|{41
lY2|wDm`UVXO5<Kr3j&E#7{~&!X5FNm8HKLu!!qtXzJ)l=SrhwD-kS7#<b0X{5Gm6PI2Iz@2)4t?jf*^Zs(EmIq`QG3G&>Jw#t;gOiVMntG==gp~$vOfGbAW
r_iH8K0kBih@URsi%)I3b{XCLE_HDL>DEJi_pd76q!@v!hD`qO*z!dv0Wd=?28ZNX7*6AT;dbL}*1X#I{Ra9IpQWcJE&IjvP6~<2arWR8<8__kU~MNF*)&ro
8>$<~mh6NWG6<!Lgz&{1O9OuJnU{ae$Oy^E??UnC&7OGIq1ZB(inN_7oY@QkDxPP+O#!6Qx}=74Vou_C%Hw{-tP&Z1pM7p`pBS{Z5Z7)k<ZC@Tez2xBVjv$N
@|*PQ^IM*Z%UryNa>~0LY<A+~b}JAfC<jXf4Khqb2kuUZLt`AZrz?Sa|MCup>s(k2>~TcS(&%?|RHs0)g~KzRb{g}#!Ysl?UFQfDn0U9!N$bxFT=#fW_@O_o
4s>~#pl$TwBK1z2?2B8&R{PedNA_>0IWZ9H##UF|eu_l6=geqb@<|7QJ(`hrbbemK3cFIIh<8Z?qfeq)KzfV=!+h7}`2jb5MOV7)26X2&P=I7T+QA%j;ueS)
;8o6&R1B`QDW@?CD3EXW25twRQ;P|`z`hs;syz;xbBd>AY(1Xi^Pm#e`bw83^^iJ8GIH>mJXZX@KC`$#7j`}RLkvJ@SPJhZAw@4c7)Qm|HWeJQLnCq4+4(p?
FUAGGSiMi>V&HtTG>)cV4-qa`4~zMI{(u^3nhR3h%fU3S2R4a=jAS8N5+X>c1tT;2e#J*wY?dH*(NZ&V(3d(wey2IdYaEFn4%aHRv0(IBm+ZHAK(cHoFq9LT
VD&5}E9JeB;=Hc;`fPR~s{f&9pvNyjlJC9tQ=WE^72h-7?GEsM{t3pjK>TY^%d4e5wz(DC&Z!%0BJcpD(dK(Xo~Lwe`4-h>C=B*7IEF~VCd%$}j~yd$2AwKt
w2YIHQz$jzfh>iX_n?@1lfYuK0D}a(V}297ELSm8`ywH^B1|h#{ObK`+dQZ-r6q@)N)rm?p)X1x<Q7k;$z!;#k%uy?W1|Bli8pI1pM}-j_ciux)tUHnzku9y
1Nf!Rzce-v?>kLyY6yQXIgjAlxAFXaK@YRNSMeo^bRAQQ`yzn-bj?jymp|Z8iBP_!x<E&H$usgZy1`ywR5r4_M6Y0fa+e7m;5hSrs)kG0`D@=e9iXxlYzlsk
%;T{k3N5~(cCQhI0jQh#Qy4J`ikoT3$>_>^O0vEjkj(%IG?Wb4jfV+5gL6P_F7~m6rc(qXX!4T&p82v5jUPR7MurspB?@+onnQL*)2BZa3Y+dGI@&#l6nFHN
qEqtcG=0MM23l#lQdKcSg7hZ)K|i#4dcU<-A<z7g^*dssmi0av64PXdqE8gWP*EiQ2c<fWChmPs#U<^xZ&t<Ag&FCdp0uQOxB3;*ChaIP8twM+s0)cn!=Xys
UC}}dpLO<Rffc3CRgKg65z2`u;7){&<EMER<K~U_;ZlRR(eNZq0iye77)MFppu-uRauB$(Z2_a$Ls-o1LixOn^#g1R2Yg-uTx;AfH3jG~+ty}56oAtMd8Bm(
*^&KY@MUl5ak_QeSXk&<(^9YG8?!G19lq{jCEZy|a6C^KLtT0PQ!>T6paG`TXtjw^2VW%vP=T+s7by&ND@E<2Em~{3%On#M#ZzN@(wn45D&(yzOX7(c7)*If
#Z9B@n+yT)b?E_*EiWx4`N$MnUR>8e@Xmm%Pj+Zni0GlLY(9#F`xeaE7)k2fgXwe;25ZFc#x#wY^T*QAwjoWUnYIg;OWpwa>^NsW=1QmFEd+q0@^-?et~Bo#
3j>SCh_J~Nm0h(FW&pa>LF6Ir&~RvzD8}G?Z)ZNSzMBnzV1xDwq2~kiWy&fX1yt;R;ZG2$d?hv|J4X69V2=`V7f-e5i{J-tx}apoJtjg6{4QZTQG`NrS@^4a
S55Si{OSXV0~YJ04QrjFGM_G88v>aVwgTxpOa_N2h5ejreQvfGu+~w#B7)?)L4SL2{5uI45M&72A&?o%+OR2GomUfog|w9|bFm=lYSO{pLV0aL>TXD>Gm-;k
c$Scr$xR^ZlCRm=42IK{EduqOlg}Orpp{m854i{599}!tX6h)p$+d#wlv<}#B|B=NEb&1x89V^ex;l^=8~U(E-lvF5D|0)Nz}%|GvM@li5CLlkZnQ!br_AN%
iNj?ol2v`Qk1AiRmT3nIH3KY&KK5XCLzs4(>$bysAo>U7*D3MCq!n(wVqJ2$j><`L%pQ6nihzhk37`tU%U-T)6AzMmrvRJ-!4NnP?3mCQ)`;7J<wk5?_<=qR
44)q}*i(&clP?rQ)2NW^Tcg8a^pPF|=@GxsL;!n;=kuhj<P6&oa<XUiF`X2yUb8ql4TRhmQ1cCVnm+-?d)Zn3&zF*k82+|I7(r;%Pv9#m+=Yxx_Ub|=rq1w|
A^@bn$eukJSGZs?CK9vc5@aZd?QNR{WuD+;%q=!M&9+NJi=j>)E@ZZlaqhHt>5QHBQJ5of78LtdY8L1Q@GaE7!r5gF6k=Gy7R^xuHQth&S{%K-6vnz@&eeA?
W>2c&Y@MB?KY*F4qb8w(JVo49E{O&y*b1p$C{9FdEEBVRgtr@Et=O|oe=Dj1pLa(d#eQ?1_H%^}p+FaF#0?4sMZ60^yX$=+R&H>4DODdaUyDCgOmEuZZn2o`
>?NA#8P8Vfj&{N<jB_qykG`jJ@?XDh9ja#=5F?1LO5>1?Z*z~y3`IatW>QG)=@`mF#r~|VVj-!=CyPGbun!v=NNwbMO3)pzCkf*TNdzg?-;Ea<)E>NVHBH8_
V%~+Y!8HqY4#+e$=>OsQF#ZZTr5VBLL5eIj8ZTa3d)_X0UMZEHsh>gPGOM*i5Jqg1i;v1W#+Q3bl%oi|nMrAU^;#Q{gKSaeBL97V0&}cm{l>9VJogo<yw&up
?gu{ES0NNF>C_ww5u4laPFi3~7%IAb*a6iGELg1)lEIzH(S?8D#nepdAwDZc)T69b7c>IH+-003Isk2OjE&M#EHXv<eHDRmT>+^Do9zO};hb3*%*8B~PYe$S
JI>-!;J0N~=;eFVV9~OHZ}^Dj!$K%}H6%S8^b$iGU%+OZ*rWfAd^y4y$+$RV7d8p=Zv@*)fjVIjJl9%=r!)zE{31JVmN~Rx>1K&?A0^A~EUN&ktxmXic!zEr
FFSfvfDc+a;OltW<j*eRVTp4IR!ycb)jXnUwJ=~zeVJKD3*M9hw1M7=sRs;>Ow3w1yGb;Jqt6wgkq4-gt1UP5Bxn8(vhqp?v(`zU-W_S!Z_b<4RzC&Vhu$qp
7y$CHU=bq=m<5YLJCYbxPBs24)6_GhyUu_Kb*4-PWnm)dvld#V&!{?$X;VMZ5JY90#un6V^C#_g;fD>clxz`7*5A6;?NJ*?=D@Id9jRx)IE^}HOOc;_sE$B2
HuHgP9!)g^cFo;sOj2l;V(F=lPrB|&-agJ!Vo~z+#Wa?_7E-O6I@UBt?%3wwcA#Ofs}ek6)uimqR#3?uyMH{1fikINvJC@T{9N$N2Q`d%A3}_%L=2<c@N#?{
`nz}V<Nhkds1OwRq((YoExB!ijA!!}aehnq^x8rjsoP6M?1e8fT9$=AexM#((#Ryd9`qr(a&nrQHE}WM&Pkzhp&11(BZL#j^kn<@V4aU5Y4c+oKBblyC{HL>
e|-6@l{2{A-xo5$#5>Xc7;VYI$#{aQFxr6!s7is3-FtAHt9!v`uYyDfq3un?f!uody8hbq<vzO27IwT`5zY<&&cQoP;RF!!B0Gp3UD2&q=%*W7Q3J>S&^o4s
I~2g#)BwY951V+cBLw+cHmm1vlJ1m3{0>CbSJAL(Z0p-r%}W)mDIMVI%e8v!<lZz|kb{G(+{>dO2ihPMqtJ<SnVj3q@30UwJ`*PdhAS3Hj?m0v10x$*8XQ~I
8zs<=R!XQ2bKOLVsurhg;AC^Pe3&=@zC6knYv=4MXR^PUu)qDpmZ}`pDh}zVE(Cnh-xN?|(WX4@9q-;#XH>t^Ic%WtXQN==M0zZPu#?t8(EZhSOCGtRf?k%K
Do&A;W^zhzUlBAiRdxQnYlBw^Pyt$=D2a9@yWl6pf)Vb@0;44j6|a$q&A|(*#iwu>s8hKI7wsk$?=r(N*o5M#RTW1>&))0d#QQ)m=G?>$BKSyGD2o$1N|&?c
hUC5$>vHr^-$_44=qpD(Y&0qIJ)amjg9_$2Bc4AA7P2H&V2$PaHR50ZV`|soI_cg1;w2dIR{sS`3arJ*rW0N+$C#jT=U{)K5q&B(m&Y(eiq5vA3BixFOQPGe
!cEnZ{#y)mxg#}2D&?fOP!pI=KDka%KE?7Em%*Apm~;y!7iPV8JZvew*m9|Ly~$#rcM~dGPg|J?TPvMW{sEW9Z*lzLDqAtGVo<)WCP8#n8JERILE3)Web+JN
reHch1(&$uz};^nNxxj`5D(R4&1{0%U3^=6GJFv|?N3$|qx_MJGi6;vDCOhkKo_F1P~f8%13@g$#EjXWNx#qw-g$^h{pRAb8ySl@tA}OeoXeOy>Y6rsPi0mq
>OV+s&p}>(QW}H{MCrF(C|C-T<}x=@a)yHN{yQ+m*~0Mv(Y((P>}ev~yjcW7Jtdl%&vr1b2VCX!DIK+8p=-%zWit0>{%NHsHHjfcp%|_G+)0+30qG+_NFkW+
XTA73F`d#FqrX#Pr{95FAR$#Hsx;N~f=!S@HZYv^GU&;WJ0o>CvI^qpXEB8)CCLWoJH71UpS8}af}o9xnv+)wZfYbU9Zj?>kQ+MtinU~aj!0hOnffv8Tg=4z
x%#>BJnL!(K-5gMVK8e?^4^}VXn+tbbH2RjV+4V#-t1=!t^A|u#L@91Xp+b54#7~+8x>0Vl2ZkWifD7vGf4r=v<AB&k$rH98CPSwMMO+P-ky{G69X$_GRT5}
5MT<q0rs5RoRx4G<vJ$8@1)=i>HP0zZBrS%5&>}Wcarx&U_oy+z6<`ky!!H2EonZ|iB8{pMLjIPn%q`_9hSauS_Q4Vw|OeN^3Nsu9MPz`HENhhkd+XmL$|kO
Ul>6uGZ{}+<DRd|^G-=cYmy;g{X%v)gxbqhc-C71p8>&cLE)`^`<2DG<GAs3v6MBt{aKXT^d>8S?J%jC>Q<KA8Tm6smWBbU&e2g>&o(20&ZUep9q!pPx}(2<
geOeoU<WOtIjCT4jiGE}+K9%!%Rnj4cek=;s5RlOb2%%&UgDI^9?1dyP@nlG2P@L3hCGiAAxUjU{EdwOWzJJWx4WR^1qDUw6fpZ%9Zte6vEd0i{U^#rq>TKl
{8}zbB9PS1N4c4CN6Q01VBcH9ml6~67jxwb|Ma8)28xba{G<E5kKMBg*#iU=%2FQz{Y4f+GIUgfr?pB;0A#Uh@Lx?BH{7I9vd@GiP1QJ2j@JFk3EI%|Dmf7W
I2^rVJaWko=U*_+)J%Ipt}`uGXm$}P9aVp>+Pgl1{thdkpCwG|;WnQG9*^j@G(4?Sk7Jj%bUpusw9ab@KsZ_8^$BO9Yz^4j1!Wb&H@yfbr|)>u`v#%dxXhgp
H$nJx&1TCL{OW!}0WAt&{7}`OlY}0M5cSVSJ(NWi0OcCmg8l37MQjip*;;SQLBH)8Vu}dz*;oYzJ?uz~2Pf<!HwmWVl>kT!gkJ})xJt(V1|N?Nk$H&_;*~lO
05%8V`jT1{op$S)Ywt2&jfKlI2KD{n#5?%8m_$~DABv-^7ctZKO_EVwu*4NvzAU{z!4WM6d$}7+ysV2C0O;EHC~R|0nO#C&9faOzV=J0l4}Y@~Z~ZOUC}dtg
A{e+_ILzSN7F2ajF#iMJWKEisH+ZISFI{n`H&5HdKT@Mg>yyBSVylsd=2*)Dn^#NJVh-C`!IEct)1axcgs019Orw>{%YRwjW`y;7Qg({&!}0A&TBNt2ifoeK
kpPR<JH>cW_x;FmH?6)*+!-DnDA3b<93F+gx3AexWB6_+HB36P9GSbvQRt4lh%<5(>3F9ulZ}XreU@J!SyB$!c=J}-8)Bcr_Wom{!Ct?>2DK%lf<>f)=u=c^
JZln;Df_Mw(ADBaqzYFp&K|VH<lPybC8vhu#7_z%bFjfhZj3TDpFAGV-LV^F>-1=1DzdVxfeh1f^HpY0|0PJYcjgNNm-72?f#L7#pCjmSYa}8Xe}RH~epI`e
bE2rC>y6nPFtFo*lx0;CS)+X2V(&J$6g|2|1~ZK_G8by=x~rzX0o$Mwfrs!kWc~4PV~B^FJdIp_m?Xn`X}wjk*Ir}6Ts1o)91qFuFm2>)`z_?Z0qf_iFdLr3
1?{?$b7xIK`jI$ea27Y)#`~V`5@zlj$`kzHvF$ijSVBdu<IPC+s|>auhJToUWd|AP<BAjB`~+4VlyF~&vy*P|V3^Ps<keI`7Rb$PT4wgUk7rL64e*1sc7bGH
KjOLkK1aRaoE!B2+}WMgle5e~!{6aJooEfIG+C8UBoR7I`Rn2d2A)3TVj)}-wr-0|U6IJH$PbJyTMy@s39|DCtq?CNRwM;T8pR$olJKF9wxec`M__|_c1p_6
X9YGbzPofdPis)?z$Fa!$swzM`1Np)AHdl3JZeJX?90>?2XEYRnyo1`;&74W>#B#(^|~B(5hJuX@Os0!_$-YOfz+n&jZ66jk-mr9$ULQ1drr+)ZO`$fWxFa}
L^hs)Z!#H&K{ZP~vKG5Z2F=UOg1f}R0z&*(kIuH$%~>$w(?n~cKZly??z{%ePxJcBiO(oT^sj}L#YjrZ7+PR_zD5La8j6~_WS{$V@x4J*A8%ELr@^~QcwHCI
11L~SLj8L~*Pw)Uw<+hUe_t3M2W{hWMP`$18jhW?Pz4(jEf~bpF_2BO&ko%9$Y|&^)=#`%=s+_Ty60=dcoT#D0N+@;KH<KQAl@pD4Icq>@n(%)aD!4*7B=q~
W?s4CRI&gIf&PmwHtxmVM?DTg{?om*l;UnMH@O6tlFkHh;EY@JS-7uAXZ;u-Qeg{DVd|6xCCW(HwmT^EBR062?%3PPWt70UP6Pk4t7Kb|r)m00{VkxoHE`fH
ATn%CC#*U*@{R%AhY#w_KvhXx*Jq&jY~jwTIB63Pwe+XB^5_e91s7%zOZ)_m*U~5h1Pmyj`dj=uoua}Y1(o`ejLDTiRGEVhtiTZn2oX=jIxH11fD-l2LAoO5
19jj|>z5-lN+HPb=M;2te2@<h)F-s?Pv=mwn7Jr@W10GbBAXkl1Rn@JQTSY|I_yHj4C*i3zs9PgzcmR~cV8CGrnfT*Y+%8vy>akWS-yyQTS{F_#|2Fx%IGuV
kU@||h|lZz08<UWWK<6B!<4Bn<C-`q;8Tvq7z5m(F?IHA1MrA;G3jecylYFpDAG`)W(4gcP~hlI-v7$j*2Pe%xAOr&yqk8w@iM!C@;gPJc#Tx8)z_5gBN}eF
WF;*MyGrp5Sg~H82BWcUI~;SiybQyMt@$Fhe#@<(h^-dzCfer(va1#1Zdu-lUyB6zf$T4_6dEsH-)yde3%FAmC~1~7xe)6-Khp$0mG$OFfFm(~&zpD_atL;n
@hWFM$D#2<*^_IQX0(UyGC8pU7kESn+D{iCDZ5NH36UOg?`DBOb%PGlHGju7CQ;~bz8LF9NTDeRhVs&<e##YbLy1dFf+s^>R@R)dvt0yG4sWDz(f(3A7`OkW
gd5knL(B4%$@Ly6T`>Hu@!8ca(KG00?3c}pEgCl0szVzQXS^a`sx6EO7WQsYuhqku)1eWZ*?O=Xa1!VKoR}1%o0kKUaj=Oa3kAld1zi=!s{Pc;3qQ*kKxvur
XYd)H2QDw(nSc*al5E}Y;)VT9Xf22a;4Mw|)1YK}%X9S46X?g8II<EC{@Hi%E8FJ1=Y`ZLNZtgdYo`*EA#30rv>>H;hRn0q@6**Q%MiV<y2}|PJL#5AH9U@H
{7hQ<J^R%c05k?)1rr0*Y{CoL__xSIyrY`7&nSp9{ki;Bz?=sa<;hn^*3yh|QUqW6V#m4IAhq)j??&?imbv8H5dk~)N_P>vS95?DxWuwV_4gy&ZMzT<v3{vz
l1&eJlz7#E7TI=QI+{WMHy3c=`8t{HyBe$qIxoI}Y&cI_R|xWVVmC<(FTh9bhKMoA*djNqW`ac1a6GtUA>uTSnacr!icJrW$|59S?<GHpMN-Am$TZ$jXWuB_
Y3qkmi^5DEjb}9j<fvgE*y7tPC&udgenADFiMhBsC@t=M?a-H$VSUD(dqHK#iS4e`DMgAX9fWyqu2Aj-ekJikfyce$-M{J7Sb3pZg}!b``l_Hd{%*$i+}qx_
sci#9&C}iNbG69zs}9L?;_&(86HGS+er~?awaA}rok!$^v`}!WS>BM#@@UoP5WaW2?xWFW0|ra__ecx*B3bqyyLR_R(@&%GBDS}+ZWxCG?Ds-}zsK=(l04)z
9d`3uBOsQ#eHW_+^nyr#b)w@m73pM5>t$;O@lohQud<86@*_hjiyJE0Y~(B`)*u$?hf@O3FnQ3NcTj{2Wr0~l1P~GYrqOf-^B|j7*yiJ`yIPaqSdz$y&_2O~
j`)r%(PTJE?d~EnR$@e+HfutohIwG&Jfl5Bun_xT7smL5lll&6j-Nb+4o`altBa0`pi(U;Q_;igwIKIkFqnmYmU+su52z`GWa;~WRvz%-D<MwAx@bZ67>F#6
@j?T&yy2<z6n;&tpU;byXdu=pTl7e1>$wNl70Km~#K8u|8gwllNsR4z5gw4~dnux=c|!@)x3RrkQtw&!si)uDb7huDydn2njY#f+iyT335uyUihk`_1Lq0}9
i)bJO-SW0IWjw&dh`0@A6qu*qm#<0XHam}0jb$4eT9HQUORBn@TcOvRC{ae&@flPFcye#}ebUjqi-b=hAr@C2zB~YC19Gl;aQ>30ek9A{p0(ftn42iY<~D`K
l>qAoQ#Cv`xC1AcOEHaFNm_8q%0hsf!IG9a+4qw4C3n^Gpl&%8@8%WC(hIFq6QDE@Oh17Jy47#n)p67+{`$8XKb&?-g!#xDeq@aLHteVEgrsVcaP(^{x1oBI
;FRPAj0%)(Xk5%*j{fMG6&y+xRPfX14Ch;n=^#rvI5i6i_<g;XNT0I9gN0pm5My_$?MgW}+qYHITu4S1nB7GE>Ozh%OIO~eBDNbTm2K{^naDj&_iwXV3ZWH>
tG4ZLtNPesJ-pNOHqXui)nRUYK{WKoXVormp1GSpx#og1JVLjU*f!wvA*x2Od2F$;;Z5DpjWHD1&7ABJycg(ne>=`V8b;M^AGi@8P@_~`XLIP~g1Ne5=L)O#
oFM!+$d>#B)i;(YRVp7U1)`ef<kZMFyp>EF1|rfhvNA~FpiQ22xS_l;D1y6Ch=!ll4-lnEK4f%bLGsrWxUiBlz?XKguvG^?A@LSciu+9HIg)bz0+?(YyxeYY
uG;Ll!Q|JkA19h)2sB&JENOg;7z*p@7&{brp*xBWax?sY0X|2jT$;97eGLn5Fm15cN?^nqv7?uNEFQRl|IoHG4wu?me6jo`yOSZ*2SGk@=mC{Y*@tG1UBo?d
7>j?HqAg~*`?XXLD$2B_+2IcjP<@nLE#wANU^RQ++hs6n=g2^yRL3fn%;7{e+N4gT14(T^&&|f-L7Wigop>l-V!)n?p9pp;>_~?~r=v|%aNQK7vzRUC1vMVz
E)R23$#6xgtwh{YpIL%~6Bor5i|VezAuKhy^wEsEU)C(OIYL_2?B%_|mb-8TkMBaoVJjtPhvig{8~>yO_D<_y@G-d4Br7Hcl`a$0F~Wegy2;c|YSMqDkNlns
|3En6y!2K4!zE24rKaA@)fhoN+e(+_(QNmv!nU)zmT=_)kIqFu?x6fG^pfJ^#LTGL<<`4MsnZclrk-fUUQo(KW##t^g}f^E>zB+U;hF5mW*ddiT+_w@_ic%z
+jIQKG~Zpph&^@m_(?LjV$=6rF#2U;pRHG#F&75z+YrrxdBEoJGd*YsgcwWxHcKt9uhX1cv(4Qx!{EK?U3Y>3r}qdC#PVdUiH8d0;nLM}oNWdd><Ri(x0}!H
$~|db^SX(HP8=8u655-XWXPD;?OS=Z$uGsS+mt%nau4!g9_hf!ojKhg@IURB#9R=J_tV%^*QMs>;)&3cztV?5G-L`g+Kf?p(pFi!V-@3CVdj(wMH0^w4zChQ
-Jt|nZAL(FshcpkK!JIv><{Vj=cBeJU<!>}e8-yDwG_&42mpI2jMFjcDvSFgIp$^W?XG3>|E+jFHRvgqUpmknk_(t;l@NuzVv49Xqd1Ahx(rWFNt2(OXDd5e
oH2KoS8lxsw@+Aj!T6yEd()%-B8rHD{Af|k%GZz!z#ov8+sr<ptmrF!;rYw^-86G|cLwxOda8qIT0>Q+e0%`s)kAD{GLe)x#{M&zeo`*%$AUCHiL*h~7q~CI
LB|wm5y(cD)=N{F_yXEkn13OsyFx>QiDC!Rvg&Ee+_$YcyNq2ueKM3_!JyT2nvv7E9!BI2%k?J5TmC}I2Do9gjwc~`(izQW#cS%Z9#0pjAIXe{L}>wvoiz90
S6Vs~*DI>|EtL@``^kO1q6>svK#o>Id294i%Ph3v2s&JVc-}m)^QULZ08OS_Hm8-GdUSuuY-%sUdujDN3w(<<Cw^#JqVV=b%#3Iw(@RQ;LX&)jeV4dMis=|f
f^Zt0tak8mpGd)abzA7KkOK1lI_Xl&NB9CO4^G54UHsEnX?f28H*3q)!(n*#a9eXM2dy3+EoS_f)D_k|v_IoQphGqw=%!$c2f*43yt;;3<;<K=wx7|cRwsxR
NkCO3P4CnAikh6>D?A2)?+Q7u{*@c&Gk2Wp_5?yH8Gez*fvDr<GF<hyJn*fYU_39wsEW8|gr2lcs1j37p*9~l{eQ=cg27;%Ij@v0C)UV2+N>72#>Y;5OY-5A
saj2c(Ydw-asr<Xd8LKk?`K%IMB$?-;VGM@rFbCv1;Djy)QkQdDoXu2AEV@h-sX^ELVV2t8QpO8^AxtpmE;6umxc?zlwDs;4k6O_35ErB@<u24Iuq1m6)f9F
>_Pk(_dT|5!^rVZ%WEXooAD|P=8aQ2(@b$3ui@E+Q|2Ps>VoGS%w+rZtyYoiRSIHDV6p{hDSmCl3M1n`se|God&vZLV{Y8gI(X38)Mjw_ZlK7YSEdIFq>szF
e@7hV#1x%t{k&bEk*=O0NQ!U;fDnc8<iE2OiQ_9mG58F71{H;ptXXl0OY{eA)0iVYri5York6dfn-ZlNbQ&uO{Q1F@1?g2-_BAy2mb((mQWg)9Zht+csr(dx
dq?9SziPU+n$ie?I%slmO~Wpa<I&F9f-qcq#BLx!&z6C7(RWvqIivgm>P=$(_C0E~s+S^|!?5K*i{ehU=5hw?j%uboJyd%B06U6ya;Z>;-85&beA)YVK-{i`
yve~e7BtncLuuwuwP`bYxbASkTv@DeGQE6zF~<0<_&*h3RRN2fp!RcfKjD@um|N6Wcg?-+++R!0g^rQ){m2Hg4>*jooSbohr#aeZYvvU=S5^ybI|nj57`EQU
pB}>F2A292qBMwZ6SDcb3GoL_w@B?X?R*inpQ(t1a|&>P6t~1EW!A*rlw20X6h3!^G&h(pfXn-qm|{Lz{PnVPloCUy*h4N{iK7wdvb`2O@SI%S3x(zY29f^V
pV+7_NiV=@3<UNR4j!5k-jDupF`!I(8rzU=puS{bb1=x^BtWnW{#={J#+@Mw23^Jhz>V~FY?-<U7r&z!M!UDsSWqp>FBW2s0tU8ifC6PNfDO^6m&YynUgUDu
i=95*p>#14tCwKUfe{nw6v*&t?B=delK9PS!1va`aaOp(dllM(X<D_AqnpNRn$p@*lDB;JD9e;EC;f*GW}IEU;3O+Ci|0>>5Uvx3E9V->729dV<d>{PIig1E
F|hDR7Vk~1E9ONWm!S|8i^sV#hKB-HCOgA00mX#XC{v_hvEK2Q<6f|VNT}ag7zv46U)XH~Mdz1kjG_2c-(`op-{n`L`(F5&f2`^bJGOEMZXdQ>7D+J)FMC%&
EHbmQT@Jqr&K4VAlWtJKl<8m;Bf^LP0c+kmw1DIAIM^ZK(q=3>yk7%v$VT65Prx~YBUKC77_s43m3kkNCvE8y$vX%?UL;_ZL>A^-|6)d|ysk)Ce?3YqRh=E;
Lqj@EvYF1*oc7QX!kduNm9J6Ivu@gp8VP7oj5uj~!B#N=1*5(?uS5d%q@SQ84(EPelpWMmcA?X8$zt(oKUkp<NVF>Hkg@GqtNEDdkHnMCm^AGKk`wY!4xwWJ
w@|XpJz*g5bmb#IJFvC%-Om-Isgu|0>F}I6kJuxq`AbT=(%mUEW;}Bt88qU(wyB1VX5V2NT&u}Q+wrXTDz`j4KxGX&t<xBgK~qp6y65Iv=ysG5Pz9P2x(WWj
0F)<d*bKqWwX+*&JkS~U&2j0VL@_9|UvcF8pybduHM+2>SQV=j{2BqoEz%(PE$*Xutz+ZCxBlHy6IUHy+*M~fI*3}0vR?9Or;+*Og?K7}oxe3^fP`BQl#{k#
@chXy{eABI8T>1u5e$L0`9mV96>!L@8$=ruGVZ_Yt`!)MiE~Yi;Y?62H8?+VIT+rV9scZCRF}#!CbY4~HAq&UwU)KJ>-{H;S4DjcGr~Cf3CLuT!Lzbq697{F
=vXx#*-#>q1Ib6t7N4mhEL6T+6<&7|SzE>0>^}kgUWFYY>Wv|ky2MI~OIjhd)sG0FLw6=JH4y04kq={tN*tgx*#yR-#5W`Q#5Ayq=xJWnvpHeb`$LM&(Cg^f
5tDUKc~8D_ARQYC2kSKnLwR{~Km$=T$ciEutOL|zTfcLL=m0!p;1d}5Nn7Eo@s{hmHqQN=blNnv|MyOT_|o4SH3brG_|Hg5LYC6TKShw079M?_NFh}aEyl!3
PVUT+6OFVGWrA{Z3sc6sGTyct6<m$K?1wc1#)F7BcxCt13Y8={^Y*~#3`u-NR(7A(msD%0F9s!_w4;i_gRg}vXpn`(sv4&)DTloEH35W^DU#_C=zPB?>cEpm
^I~{H*@&)#lK@$-`;X?fr8ZR4@Hg<7NP}`CWZv%yL#!QIn%*?jVwC~<+>I?wR6QLleHEaeaaL+P%~f0UW<%7ilJKS96>S`2<_857F0V``6Le-BC1##9bOav-
hpl!pOTjhUie>UwuVhfx{2GNTgzmy*eeAk(={Ye@L_aeTPH7r0f|&i`8Sx>PG(T1^ONLT)05H(}BBo6^<y!4l>LsB6<ptrPH22{0G-R*!2QT(2X&Pi)Ii<dY
_TFSoc{C!9gur8ekK1J|x)1eQOq~KcBr$Dn>0<^AID*7MAF9o#{hHdMaSV#>OLv7;pn$r@YjiXc*T`y{U1-La4>ps6ldna3Cyw42+b~W6ki>Gvqp8@wIh#u;
`WzUiVpwbhEa4wphKWuz3Pi8n`|X<f#OuX<`rLxak67oSN1$7j-jTS-=WEi(H1<}viYGt<7KCMwjZY$OY$&erGzFKN53`hrS+9I!(rEONdhDRZ&yo8pq+8c}
%(sR)XW;RsxZF9yv~3k8M=?buj{&(^urvb;E~UGniqo9Izgr=W|A`&QEt7#}m(O>*Yz9>=qi+|_jk){#;&nL8lTXEt+Cs+0m!LEOr_y6~{phvm-#L(&IDMHG
RN9zer2P%WZhH%xc@mZ8X~FZ@4R%b<awMQb<mq`)yB>5i=3<13i1;2Dx@abjj(U>omeh)k<DZ&otgvYNGL&gs$hxd6^VqHW7V`}e%PV|aaC;szeJ8KycIW5>
T&O)A#J^>q?7hA`HLt?7y~K7i9*60pIg4r&%8t$=@-?B<^gow@O6?^xL-H>~{K$P7h$&ZSe0JNDIHwmY-ada9aEF2D^Hq=|Z&@^8MBNPs!^(MF%t3wEvKF#4
B;6YSfV-(J{ZjGk+KgXdFi@Q!8sV%dZ{L~rC?`WmjD3*|S)5=tr(q4CU+#u#fo#n)6a2G0f$Iw_+wb$?!uc163p;sig%SI^ztzs&3Nf<(FPd91pkgOy^e7wS
6r8cI5W%-I3e;r&89wcUaW^M<ycE!oqj6VpgY~*d#<J~gu(M4o#m1yy&ssPp3`+~^_9>1#II`R`1>G#^s(G!P1Ew;3F)sAST@@=^K2xlgS8KVx;!Yxx7Lk?0
?s#9+$y4@Li}J@U{ipIX11wDDR~um3^cqRfA2x+J+Zjhnlx=qGHkj*EjI(V|r=E8UanIcNylU0RXVM81tkK6a0k=O2i2)`peyJkzQX>?_uhv=TH?J<3Ro~>q
5c`>nimTg3_KkA?LS9=5q&6b^;?<5a?OTXHlC>3mvN5n?H0u5UYqi9n+WYRJ{rswerDoZVq%V@PV8LGE@ZkaWR|;FDZaFf5EO<R7vi9`IUr)OuU`DE`rkD)`
Yc-#gMwk?Oc>CR+=_)H_sS{EIX~rE2!>cv=`7%W+gTXprn1@z*+m3hJCcae9y5LC@MWhV|@FH6dUFetTGk(@$*}47N$;6nB6;`wcG9^qpfmdmx*q}${K+wz?
n=~Lv&Pohw%gpg@BOYoa&ENn8q*+<TI87??lX%Xm<|xZD6d632*E=0uZHZTALK%1NF)}VTJ?{-HU2&xShadWN=Rh8b60$a-4xboIdR$nT4gE3-(x7G`Un9V0
-w|S-ZpYDE*nTIMsk^ib*A21Q?Us&aGN0zIlbURL5n~~<A0rmV95Myc-53#S3H5z~696UNmtL;iN*6XHhT$!2PBJ?*pxR<^ehBL0HQ*22yhh`PzKC3`G6Nx{
J~kox&r}6bti!a2@&Y-QqRdbcD&U>XGu2MY4m|3Kw^Gy#YB}_dRjWWofa)VM0j|5Z{Sq4<rBf-*fYhfQ>#L7Z;2_qXGd`MTdMcd-)>Xq+aABzjfLUWvR3Nzg
RlhOkL`>RieuxH5(zHfnSc7-?%sv{v^j2Uge{qfT!E$=Y*XX;}JX7f=krbfI8EY&>F?<v0-I!_`mfy3(X-Q3qfSNTX%OQ#&Or~EmDtV0nl-cUPSc@z%1^;Zs
Li97W5S1}Pgz>mKR|6Y2{UPk$7i_qkPp<{DnQg{l&o@2K@8C2`_iOF^*9^yEfVxDkTPh4?F(aaK_wpT*m_h`Z^*6(BsN>4JvB8Bp-bJ2j+pBm)bP*9rh+i0+
Bz0F$#WTc+SspPH6D)`L-#Bp6()$=9!J$YVPkt*8hkWZOiV|x`y)ir0jfAO*Mys=tOl;sa)^*jHF$y#113#`@Q5ZZ<{998>+lue-%ZN2)u#myqT{RRIqq5aJ
qvDujO@l(rGTS(eNwqNrbM<_y@5j-`y<Okql;3x+Vo+!<YL_+KAgjizR)0B`mWbsrs6Q{eu8K66wC&`OF#_p-UL4YrFj91hb*(u2n>pV1B$wBI7OSQRo>2@j
=Bnmn-D}t)uiM^gm>H9TAd@ixjn5V9rm1%2UZSNeAED+fKk`2&l+z%pHU{CLnC+dV%8TV$YQ^_X@5`{{QE`<fFw`4Tf@UN=l#v8$lFO(c6PE=k?TklXB13(F
<iJF7%N?}p0HaoEVkp=GgEfe=#V~OIN$Zix@?r<6p!<2ix|;8328()m<G>iuyAh`U`p11mC%J?6e>;jn`t->9QD87UCn6c&@j%3Fms2vf#=a+&aYB}ZzyxJ_
&g&A+!JnsC*iX717Z<QTRgioqlCqO9AO41OxAyl1;@yKSz2FFZ8F;D3@nR(!B(z@q@DIzhxz#RipMe*F6^%JeGK#(CFcAR7hnp^%v!0$06nrwocFlYG$*Le{
blud?DTKEz)Pa?3qQP~{<?WD2U_dJ_^e_nrOLZ;g6<)JOh|P^+Z0EjVx8GI?(#9~LyA%5wZwjZ=Xqr^CPkLD)qDvU&<w`IF%065p)#xUTs+t{c=u#iKOZ)dB
&|URrU8;M0m(%A5#rcPFORYdD+S!kl%${K|0*VD6y~H8D;*Fgk60PD#F!e!Ua+v{O8IXzkRe<{L2vQrdtaH!t^=W4qW9kyDFacOas9zGZ`nB3XFu|QCA`yfD
I1<62LY3zJg_(G%^E)GEJYfRg(rD=qg4yKw<}bD_+5m0y9l5xW$5GzRFP~h3BS4>GuiyU<VbVL9t&|The~5QOH-#W2(o_Fq(l209zgkt2Ei4OdC&m%4Sh6%F
L1xJ@lV=lo{Gq@IW%~xIg^Q{3jZy_J_NYP8P%kp!Cn9?0t)4IC1HAbve$o=&Bv=X1@VLCh_X9cdYUUziYnBH~lUy$Ig|z^_sxKPaH+*thL3Pbz<u22E2jxwi
{&t#HE>xz_C~;I{(SoY|PA-?K`~=-Q(=x)T`!5bCu*Y69?paX5m~^PsYkmq3m1HwB{*x<>uRQmyS8Y|iGfob$ky6lO=5kbf^DhT=g7arg*yU$NA5E(dD0n_E
)r{kVQK^Ait_rvWW1m*!rlOq=n8pYu*u>x@i!TH11a580L4we-!jJ?LG0k6`>AM*06o@wO*%Zqd>_paCXv^64JGd$1e_tb#nlAznc!7SRMx$~S`jdM&vZ%1O
6u_UWh#aFsl*>(dc)NkMY8<W&c?opWQb2Ws7B2x6pjPQTe>t8gPW2tHV+Y0$!Ga-2wKt&rzWNAFz4ijB(){Afv;6W9GDpAMR4$RVwu`&lo~1<ch@~diSDIs5
*;$|i;521xhVR;Wqtvuh$9ASuk(!R11dg{hE=*>`gw?_VQjQ9S9u?0h@m%iydxiR-y=iS}2X1n@3Wy<nXHGwE1E++^qd{CQC<TesP!ik+H>|Vj#G13n@Lzz!
JykQxLILzlo01-WVqxx+!3_s1|5de}9v&_f@wx%mlff`aaVCR+e<~tUBC7=HqIwi`$0ir}+IN^T@|;;O5!B~@(O4RQz%B~&C!6gZboJ*2(M_)Wx3;JuYJ3L>
LbZSEm&cOLV@A11;{g$f+iMyY&-tKKE(N#_gVi)}!s~ku)_^t2Ye+L5>Zz2?-za(SeP#c)e{~1I_`GT=b@>lD-Z>R60{i69Nn-*8@cj45Wx6C6J$ZUZ-yF}m
%04tpOQ=)frk|_Ar;-mxJ@QKBt&1)Jjw@{c2cLm%*e@r&CV$D-o104_-@TiS_g3<boI@SIRjGI+EiRUx*-%C;*e%ag8o5pj%zMJWz*ldNF@q(QWV9@YJQ4>h
fgqh(C>R7-#xPv&ML3@&SqAzoYuIV|vNOark(B4=wjxLLM(X5v-fIpADkg5QK3^-$Wl?cUm(j!APN3R!)h##*0aQf15Pj=lNPXa~&|cw~`JC^mJKJ9DkEa7+
j!VfHXhbouXjyH?boqZR9Tu=cs)Iojjs?R=IR@GhPx|n9c8-ea%gLgaZ3T~Zj<8MwLV>)4#KSE4XDtsEOyz^+@>NAt_g&9KV%l=*-UMx;P?~L@WBxDS$YMUH
8Zs<nU=nE`ad#vw2ha%uO)jP|_!lw7Cd5!Jk`68e%Ngkv7QhstQ*Sl?!2jt1-pBQeKn0JF0xbjz)rcTe_vIddY0t&@7k&+#`3)(3=&?c%GmIPB;Ln|3hi*Ed
TuJ%$QPhhq0v6b4B;I3yWD5<OQN?v&>EG4`;S*Fd@#njq$1APZ@-b#gObCeQrU}1pSuFt+AMja|+H0KV3kUq+%p+N)*ox#TMN@e8JgCy;Ok>W9_%Oiq@j+_Y
$36xuj%8N+DQghOVVK>sVVv!TB$3wSd||BqZpmAME%sY1CaR?0ROW7h(f1U7EJ<0BVXoWQnK+3}ra4+DAkb1i2m4=7&mg$PY1QwJ<()LsT-!gxbm#6-jVvX-
ipG%}2XK2RRD9m};1J-Br?9u=Jr1M#wOEcO8eaN7xNjY59xBp0Fy<^1Wn{KbUQ4ca#?bh5PpYeu1O-Fzy)Pcwon`OFQi|BUbeoA_<RS1rmE-*^3H0k2g|Ld&
I{3mObF;*s__%+s4oY$Ast1$e_KL0h8`C^v;zW(`6c=KJECm|s(*&$;hF0v~q`=F3fJGq-cd>KdvIz5A1ba^K9~c%saxp^Qfz%YgK`a8DPI6pioHuQdjw}Vb
tQ3N++75rRYLLsRK?nB+QcuBs!75DT7fab~Z2T+%R$J0`7NP4>t*J5*)_`G-mxe4l!8hS-o~78n2d@W(Cxp!BrRInX1VVr-uIQ?BtfxmZ;lWKuLrbY2H@>BS
q?qQ-h9kDcp|$yJs8j2j7to}m<Ws&YSwJKdhlnmPh-48FeF)T8Kg})n;OsjhuBCrBtu;Gu;XUx}N+OHwjyO##EqqHlq$#x@qgX9n6Qsi*BUg%!iD|3n*DV$O
2aPy@>LJpMU7EPPIViO&7bf{(gL8Ccr<M}kTrNCj2B65PIIyVx*<0x41}&1*(^U4hd($RO?H!IQ3&jc_BhMMrcBn#bPB=Kg$#Wnxj>laSLLd)rY8c5(qrBkM
bRGX3*vAzs1^L1pA?Y2D15<#RZ#m`$nQisyIjr5(j2IoXJh29QVrcR)R;xMJ3Oc+i0|%{U>L-t3z{sjcq<z^InuWv|&TLGWM$X>6W2%~nAv8asfp2@G48R5}
0f^05edS7qWf|CrE^=B!v7q8K7wbN*3H^>IB^I}!jm78bjUZWk{6jS=#-}C|eir15Wl>Q0Y8{&U&ul)%>^scS%lc)aL-lmq3DR+)2riVX0q-hgRPCAkOd96v
AT$|of#IU|n6s&D5DLK+$<Hqtz4mMnkOdzb5$G)|5Gpd81Br8=e{7ics_QX?i%d2b$O(2wZeCJ`fN<d<4t-85z4FQBsQ16hDj9udttx<{^X~j|l#`c)-{`VK
-@ouf<R&CEcQH#lpOSjTvGtW2CiE974AM{w^t044noahEu-J*&4H>9@7gPX_K~$OAp*Z>6jufStz%9zBj_@i5aJuoTM`j!$GA|eYEa)TK{_i82PpX6>GJXWz
1$S)>D=`;~<{AVrD=Gs!0sF2zF{?~TAu^GDE`u~=DL5?3jI}X5h)`XpSy%YIdBo7C^lr}$DgmB7w+<j}lw-Qk#Y1(E1D=d{bN_lm7B}g8;Cqi|lsEi)ovlYE
lp*LT&oMYcl@SZ}^NZ%E=EC*+tvBwuo-?<GVi!0g!ddRopyx|G8tyu~EGcJuR7o~Wr6N@V>TKW;vp=T5Z<YE3OpV6~CcxSU{DPppAct5S?D2moGn=H7s>^7H
oHE~=<<cJzuj1$~Op_$70mv?cp(B88*b?0k;ZPr*0Vx@?77G|gv6=va7`;(*P{p^30F<h2K!wfY6L?<93CR5SbcP7DS%C2=498JRBC?!%{VzDPet*y%5}&?%
P%?tFp-vjQNGG0GRU^da%sa>obSVZ{Ay3!YRJBalCpkB|R8Yrn<ry=70ds~}6S$OI+@GJ$bkHu$;$KB610@>KLE3q5th;Vi8_b3U;xg<sAs%~94M}N^gAHXn
5!CuaMvLy&j41(*d!q_R@BsvThs*p~KN1~^ysKW1g+0)!>i9-ZDR|3%J+v8~q`nO(#OnC1W|=h8U}TXkgM^eKCt^!%+X!5t7-tQ`0YT86K{ydzy}{ZSC}Ai3
eyMjfE5Gr&AeXI=7>(2#l}sxK>Z7}>tFq{CBi?4))?j1hqbM)iz5R>0Ox-d#g82&_eM=%DN91;q!}3)<j6TTXB?U<o3y;PCk}D_|iA~&n4yqa>lC9Ee2qrJ|
sB1B|zZG?SJ1>b@Vk=>_p=|_N9vwj_3yxBH%OaJvsr*Js?$WQ7J?}RuJ%+;2eV2s3s9_l<7j8|+p4S*UC<Uq!$F~~$xAKA$|04Si2a5A%2huq@kCD!O$Xx|Y
i!II{N663I>?i`olm@J@N*BgM0GL1{LrLs)iRBVT4`=C2D~qb8brd6hJ*YD~5;`aWTB1j`FCz;0s*oOk7YQ_~TPHgw*Il1=Sf_$elNuek+w1MXI=`wXsS1A;
y3ElK1U)AP)P2EJaNnK$v>n5WEYc)N-!RSuwKkR|>J3>ZQc9H@9ADJvIJs<lbATukL*o#=>kE(ltomJQy)M8=4!Nbp@lfw4C;eM4Uf>faO32s~rKJkVy!n8_
v}4n+;kXhK>z%3F8FdyyK>_e56J_@GLT{Gyq`&23XA`;Us?qg=i3IDFHUQp(Tu(a!#viye%go9r31o@mDVjMlHv&a1`O)glTvAf{`sw+KpH{is*DEN1yWIHb
o`WhU1d1kaL2}C3R}KdD85&9OKE~+pO;WOil#{@IbV|^eT}hhN<ZLV_0x+Z-e&JJ-(yy|}{SfqRe|_@>kVo-=avE*r=8i6y(+o~ne@w_H0S)vgLakow@_`{+
^n}j1>m2LTptSWtt!<HOCD#vqcul$-4PO@~fxN*E3_ck>E{|avR08IXV}NO_aB5NryO4Fi7kLa!kgwPiv}h(iI_o9=7r-4?@6MLgC3i0JCVmEub@*QZ+%7vX
@{4$AU|(n12__xNgEMEEAiug!HYtq)7YOcU2x&D5ifh$c7}&6ymy3duo?={sCJsBn5d(K)18<}e16=?Ih+V#9cvtSh7U0V-0+IdtvOn||^$ueu2FYax$Y<e*
EoV_K_)u+HVQ(e8QgEk+9Cz6P27Fa3z3+(CocJaKI=VTxAXZ+El3c3H;5#>m3EjiI_=nN6lnto;J}tHkG`|%RBPIcel#-L=wmxEBm767f1$PQalj_&6N38<z
zT1X!O~-{9XIO5}CAtUROB0R6wE(waJq}uT`P5+py2@&vwJFqC{#4U)$8<lvt8FD$_jV6H@M!7a;v{4E!e&+Rd^)QNle74MzBN<aK1lB%?4tY*B`JZXHd-U>
yRE-rbH3(dtO28D?~ZFW3hX{8$5gnx2*jp1ctRx;im@6}wm5)0Vy_W3k~VNeDWuXJ!Y@f8M!!bkUKV{CZM&?#B?&GaZ3?!nawnXsg%k(}dQAWJ5~^QLe+$01
lesBVPeG*0NW~=tO^9sZncRDOHLVU}cEA6ohh?luykeBP@QOjjKx7XWCTZU!B?1E=i~6=bVkPHzXub`x=4RxB_2<$oV_nVa*^wxT&-@I#IAJ94R_JaE)P>nQ
8nF5(0IF~ezKGw9$7{eHF(dbd@W>n=a4e@JZ{EY;2pH2iU}3<tgiToy|32@prPG=7e4mGC)mJpF{+Y?kBs21yq{+!Ie8m6xe&?vY2NQ!GD)~G^J*pyY$2X(b
7GVLbOe7c(SWa-Xr-qRh6B;lL$F#n#)-?{g6ex3SZM?FnG%^xgU1=l>9;N|IXkH&(osbQC>ArYie+oLux422v;ml29wFR^1UHU5|1t1_%AP@381sav_se)T3
Tx3Z<Z8c1^t9tD?hz1~KoVbJ5Bm!GSdLae$ogObSJ8zeXQPFYJKImQxyX$=2qd?*)n}V&Bqa*<orOU%%N8DCvu#7Hqg5YXj$bJp3j~dNDg<&~dSj-7XzK|n+
h#?X20)s8&NWw3P0{^T*X#}b?pp7kv4!=H#$6pm1rC1|5x6Da&lr;yaUvXfYXpE+w@w>3fd9C=!#C9|+b3@pKA<!clLAzI0i4IiCxSsN-ER2N6`0{1z7-E2{
?nCvU>&5@=qckH6>0M*6n{j&cBrwO*`JfifG4#)5rOcA?(LxP<PoBtANfjdnV|lkDozr9?bb2AtDe^X%)G_G$5s2I;{t2m+Hwlnt8&M+yZbHwFq47Pv*B=xX
aF&D1vQeqgbKU~>#4&ex+sfv7Ie8-i7vG}8T@CC>zhp5VreJ%M?1|mG1xFe%C5n*1Wgk7RTj(NvfeH>x`!04D=9?*A;G@YB;46qHMb6Yv^yX1qIJH;+d?Gj-
{8I}Q=s%7CwaQ3@G4enmuM#~FYiIKS<<jD5+<CeXA{hbTJ}$L6Pvj&+Wl9&&y|wc-^#HR-uSDxU*i>75`TqwZ3miWGh;;68aB@!#Cw?Pd&~9x57Z>OZ&%g6%
r$O9qlOQ4l>y)T76k!H18a^eDA<}EIrzZqo((ggWfZq$ij|V3U^dbT)`4O=P@7Yx@rynjU2|V5sV9TF3p8|?wL7ZeD+hFsIA@r0X^u6QAufraB3!?vVjN0Z8
ca;;lH(vnLkr;_;OLrk_ISwON_#DXpP=LbLa$IT6cQfc{38_(WfDmAw6Med+AuiWN{e&(avaIS@R#%o@X=KF#6SZIvAJSJ%E*3z*9`GR)W0P%gY8xkHX0#TR
8yPe#2aJ7(!`1*4kgd!s<e$-CAqdx(Ox@ymaAA|x%)p6ab@6brrAf%?#oj}^IG!T^cPSwQ(eQnH=l2FEEYcIUkA`jr^5Ap}e%EZ)yJ@|vKl$^ZApxY?`#46@
nRZlN1UsHl+r{Ghf#%e`u2`<s7D6ykvAiI(WAp3QmZ?qUzE<Gn8xfqXYmjivWQAP@jpq-^v_BglO#qNYz(l|II|{%+j29NME6Xglt7c@%Qo6mHq4BY4ARxNu
my4=-<4*l?pgPthtF_KkDPj}^*8U*rwug78G9V4v=d*nrYhTgT$Bcf^jUdD4w>kt3?b9^>LQfI(@39~S)zX6ljtln?@d93aY+HC4g7hI*B4_wYh8q>CRt{$%
0&-uREiYlypm|GMn~AkEKy7Xn*%JoLQ>&oY?%7*HAOQtlgvyHGdELMOF>Paz|B$OQX>+_sNlR+E_Ser^K_6^`Afaz$gMZ{)|EA;H^)&^Vv5kbD>xE=}gd$G7
A0I5xVMy2XrU$lt58RG1lZmtgmVr_iydqmiP3l#2Y9A73=Jg$`270=?XkBZ|uwtlGwM~XwziUK)5MP2{UmpjA9q1deIHW08PdQR-`crn$SInM*oihRG6B4}l
`yT@g^|FevZ;$GGQx$48dBZ-*dh2$zg&VjsNj+332_FGE^2ax%=o|2vnUCImPyI~j@C0q@0+yf|-?C1cMjn19%o2AR&*}&Ucs03>{k<3_-U6+651Zl#gz0Ru
9x^HF2Z>I^ITzZWz+{3jj|%WC4ClLh78;l<Y#9z76Ux`3gn(fkFFmspr+{fm%}d{W!?xt}nrD)nq!1nlzE%%Ep7{ZHE$m=LCI;|B)DPr}Ji2;MWB;21haLj}
axLDKlDNnB6L6WibwvZ8w}g|Igz`Sv1Q#+U9swrb3_+=rT4|jk;j_hfqfa1DDQPy^;?#xah<<q;Z{GCWj;g&PloW1U7UL@!h9L7)W5|}m^znT%{~amjEU<H*
9)O|)ddT}5uZP*8I>2Ac<^e;e@!l>S4|U|O17*?ZnY}_FN25e&v@k(?tyI6Zzo;S}?HvW0?|q;v-JuC!!Sgg@ofE9FBdVp|#}$k{vwaL50sS#GoD9ZedN-?b
LfDy?ff+ho@zH(YVNYwIO&qV;d<$4-vmkr~fAVNWqr3Tr<LAI1#GF|wv4|WxlMI`lPCW%vC0^-0r-{4mE}IJgd#p3vY<Hm?5{F*~PRHUy;i>g8-N7r{9NnV4
$K9BYR3c-m90g_}9=SOd+i3v-W=4y6mlG|Y(jh!8_zk?!j2r=2IPdRMx-L4o4*@7`Nz3taqyA?p@TEFh9p)Q0VpS|t-ka!9eINjXG8=<?*%HWtOu09$x#XJ*
37or*dHYfS=K+vBfZtH*ou@@~T6JYn*1($)A=t2#pW2UMF;Mkg^pEU?+l_SnyN>e*WZatzwK6|$qi4+L%mn6frT}?%C`wf<)oPe2sq~u$flzn50+oEFS9;|Z
MQm4pEVJ7}Yl&$tJ_MTsMdB~+j%;mJqb$@*E=pSO!xRc@2(X$uzxta2jS8Iqn<*gsxPJI+ZGTEQAayK4?(FP9%1oNHjG*IQ)VO95hmG;#RkCsHBK-;JXjy2$
-kMLGoaT6b>;<-ePacz=Fjd=yP2Cnk0!*-Jnj%4V?{BU^dgAlkIpeEN`@4#)E#7z=aTbu84smF}<srzNbAbEh0Q#(6l>;f)JVe%YzDk+}``SZn*tloECXgMp
<2}`!>ko9I7)Adtdzu1p;&OldWC_uxJfYn)1l({&Q_OJOD?ET!nfqByDvygyK@AFOPH&&8P)~Yvx%J;Y8C{uU%jA^TeAJpFLoIWZYvcFpmoPc5UZy7NnI|OI
R2G3O1?_TXR47*|9T8E@3O*v-fY6x_EmM8*;@MnrHdS#n0R9fo`&cz9sMG!1nFZ0vk#E^%8Yv?<ijWUdelucmc<pa~OGudlH69>2!k&ixc$d7!uWd*`7MSMR
mMzNunA9HCqC&QVLf7Th{!NjkOYPLhe($ToBA8Ch_J-RjgY;_eyo%b~qSy%o8pgVvl{1(e`LxbvkPVwRPs$P;ChW^)#_M+%((7873XACrzIJvY)3KiJCBa%K
xzf$Ncv(1Bm;=nn{A9++M7wv6G6UBl<tAX7;Tf%lrI-O)@|t_57gn`1*FWt56OXbXqj409NavS&dk!n5DXv<eSA;X_F?BCY5eFC6X_A*J%Y5hS2%6cWGXP8;
%>kp_3ty!v`Bj$=%qabO9480Wm62;F3Zq*Xfsiek``(uY5E)9DxC<|cU}**IRsvQ0{6>oT@aLBSwz)}vKtV3oKzy`<P7dF5>)975A4isw<tOJVvo%e|@?k0;
!U2N~jZgF_%9b#r?%%&ft`AI$#2MC=yFETwP6^T@mJjTlu-3x_pQ&H5D{>RaWf=6*DLuuO1t&hXYpeQb;)0Iyk?|BUU6(><;c1ourQ+8n2m3|`f+QqPn%x-^
$EjOfy_JPX!gQf1%`67MUUrMEz7Buovkv8zDV4hd0I6>C#*R*f^Z|`mdR6I*iIoh`7<6vj%<Z8;mHt16(+$DCgeo?b1LVUZ58dCr2|M4KH_;RV$%v1WHkAP?
<Q{6sgcF2x>4}?`l?RRT$*bp-SYQm70PfenQo5hHhfM9q3W}7Alo`PMft^}gUQk3Cw27+};UkeAl9UHzsD4w#6W2RmfM|v^o{}xDG4_-K7V)KqGdry?>EMsf
8tc~T);NBXl*eMNs`#MbQSreOUfi|Y@|U!eD6s;`2`HknbJ#28&fIl(tcX#Q3h(S4zi3c1CcxdWnC55A6(;MG0^<)oRIDc)%5s7yuK^%<7fW1{zisWx4=Y>@
HRmW8SD*+a!={ojoqX<55kiFR9{~f}p~uX<43Z2O9*Vp=7y4I^XKU?1Am=`|k^=F@7Tc|0>S3&o?xy8AT?z4#vt}aBFkbG<SVOMmOtmov+mR`;8Z9LL@4gB#
F2L@>oT>7W33BZK0flfONnbvHPyb^Q*^vSj<G;Ijie;*^1s~-x>G5-ra+JTB!fwOG$Z^4RV<L6`kQd(nRYO9+AYkh_JiOvS8;}Iii-viCmJXCzHQsf!7lDuP
!4<wh1Cj5{R2Yhv7hI1mQ<zC54|d!0y9{%22kDOpHO8dP&e0mxG7`u0lx>dzZ7fAGIC1TltlvNLH<XS%rw#3QsUm@XpE`kQT#gBsv-t<jQhTM!|C`>Ojsb8c
9BMn5it_9=k-2k?GzpX!43zOEDa8_KZH)%xFE9nK0;aCyNnb#W**f;#I6&$A-=jdpj2NTJKpF39YJkY)kBkC~a&k5b^)-Cc#7&DlS|SPetV&_E6(NfR>gq3k
+C#Ql$LWe!%}}*dwRoo+35o>?h`}CY$4%Dqi8&s6K*H-+t`~^`y%T-oCZHCyhz9-W6>C;{md5AXI{
""".replace("\n", ""))
CA_ZB85="""c-jC7K=!{S|2brwV4*{*-8U7J#!W!J!|yN64qmw4&p0jQl3bbhAM?Z2WhDVG4Q%1i5c}4*NT;BD*pe{>u`|WkEhkknt0!Pj6XT{|;(u5qRI?Kqw(UVK)2;^J
0vySmYWHj4RUa9gayUY7Z_?SGt#cuVB>9<+^vMaH)lTB>Va8)Za-qWpuH`%wDZxh&284@xdAPs}Q6y|UOTY=ApG)b##tV+=SX!Jhm)0T?$<bN>>mmn98i7gc
=B^}0?#6o?<kstc$V>=~-HPhUq%rQ0cP=!`|DkfYA5HS()MW4^>&P3s$^W=*$-p_`sI9=}?tfh(1SlT~ru_S|xh+TG1bi+bB=QPffrN7Y<M5fubq@aQDX?@u
)ozZ>pq2D%k=I#tq2&C1t0W(_8k4Mq44`F1V1s_NX@8xbdTBQ}c4WF(41EJYjAq~rd@Cg1E=wH9v=x<gA{&S}9H3t7z8frrGq@lh$6yvGP<K(fD@~FlIm6aW
wWTmx1+1WPQ}^-q;xd?YrZigc9VYJV`I(Aj)LzemBnmnqqd(_$7W=38GAcNrHKPsyjEjyeCvhgwWfR2(rOLq!F(d%AID*Yrw0(>l3MDfP1@|UMf{0!%zmDYV
)5$`=(>HDU4`d_)!-%BTP8M{!m4y_RrFXtUZ}Iu_{&e9zqN}ex)Od{&fZ{$R>d6E0-8V53W@#WpE-!N76enX1WO}s?eY!+BIkuA8w~bmcB>V&tPkYUuT~D@)
;HBW6b0PgKpmN|iEexUt0*X$*;)OBhVI&P~h?M>L13!}IuW;{aAZGEwi1X@mj(XrTTJzktGx0ZUea|H3Hdh8J-CX%k7tlK(U<9>8gY20Cz!9TUFfhG-ii$dT
`bv)^_}cDn#DyEp$wL(FgR>vT@(1)`W!04GB1il-gD3+lwX^u8B>KYRfc|1v9o>QZssbD<F(pK+H+Aw`)iIkd?9zu%`0}f%$0Rr=x1v_B=WvMEmN)pgVeyI3
2)yB$68UWoUpDU@=Fm-Q@|GmV(XNk8U`%^0m-doi#OFm)%3sB1ZOb9su_UeY2xBJj9z{ka`LMmPL1hanoYKLkMacV8gIo}%Q^i06raO90Eal+UY90~4#U=N@
fOE+rZv-<ki0@*=(fhw;wi>eS9W2^bWDn9A2JoD1+F|%6{v>*+NG|fc%eL)a1V5q#&8{dXnOlaG73(9s?L?fd3gAX(+-N5MZxChL88Aw>5kf`iiTu(5#46D5
v<>nF*y-Tl1Ns#m1{s<^Fem?hAQ6_>%Lj*6oIsvA$#_O&73#o2!z%qh4|@d4^l~asg2psnEG8W%30<~g%;Uzuj4nlkW*NEssi@5z|1bq@q%m951?JK<PPB$Z
C;hO!dM|l6tV3Zk7Wf{@nN-6m2k=aoFJf`=R~L1bWB!f2+TWRGC;TW0bO9gI;P`!HLYrXN5oJ*ElOVlbJ)H7VAZ6|zSv+v(Asr6gCk!N<6=*E#ZT71D9K^_+
UEFIIcdK1F__#$3;eBp9+uOs89j>A`C-&9_a7&zZNA57`WZPn0!`oyoEFRJa_s5p7IaddYe&EOY73u!`Cl}Ng%pE`cMQDBt*9_Qdjk!yN`;lXb4d$mb<e3k9
O~uq4tncKAClZ}1t{gp*h*gWd!;t$J7gxQ2kL8emzne2t{O<8h^WtU}jre1vC;1t8d_2KK{j#aF)5v8I|8I#PRAbY2mF(C3Uy1iaIn|Aaw)=yDCkmF6`{CsT
l(~Mf{P~@&YUFdVqx+~Bw0uyK3{Bbav@Kyqt_%1}C-~M5%IY>qmW`vN>4dyNTL5Tza_%`4sS*QTCu7g*D}H(TY3l%cCl6V^VK3_dmTfTCZ(=!es(9j%M;W5C
oi(PAXKNAT#tI8e$V@VnC;8FX&e53yk`Pa63}KaJZUv|Zsc|Hg4lh$LV#Y>a-#rNuUgDHACllG2kLB8AI*F)ix3%nsaof?AL9oYT*a0|{5QJTVPZ19{iZrSS
C;MhdwxEk}P`ebY)g2xYl>|`Z>tgg!)qi<<^7tG}{Xi}Ls5CEoCk!fO$Kmom(dZLY9FCtwwa~q2@ny?Y7+(I7@NZ||f9eWo?85WpCkOrl(_Z7`6no&Pjj5q*
n+9-%EFi8NH}#^OX(=;GZwxPoJdc<^CkBDEY5}xr5>!u5_ofWB%g-w8W&vIZiL%Q7KtoE!L$;1BDixoSC;HxaKC17hx}y_d3GoO)oTt2FMFpSWlva}sl4HrU
UiuUVrcEHfCj-bRvJ>qg=wGarl0K1iWPW#+pA;WWIf&zmrB&@Up6*eE0p(Y1CkCb19MJ42ZOm(|FA%+CFF9)g)p?$!i1Vtt<kOD9`a34*AjqKdCkyVa1u?lt
Z2W~J7*ZNs%ukCOC)?cYV8D@1><x(7*7WST;Q(<@Cj{bF(fLOED`Z*robkw;pu&8MvH_ga?FrA;UAo6t^{L#uCtmv;C;cn+bMPwG+h8#w`Y-AX<HW!0nh-A)
oUKBF9%!lqw?=XRv4-UxCjz0=S_MH1BO8rwqr%fl5hBhHV;3nvBcP1xTZyeOue^v9GZGPiC;Z6k>2QL6Q?R5EEm^+{UmbuW!Az;y+cWFvN7I(%)c%OyjWB$)
C;nzE*JF|S8QD3aKN8tbJ8D$Q=y(Go4mQExw>yJNmQ2ki55m#4Ck8wZG~C(ulQrmZ?$#O6<)36B#?4S!hHh*07~v9oSUSVwT~DM3Cjzj`{rrE&B2#*lB1zG+
kL}w>zi)PJK_iRC|K`)HD#H~1)ap#WCkKNA=@Lx3I|d&iWZq9dm=df|_#>f2h1U@IB4xdahB-YI0K|r~CkQ{B1QT*xrQWtX3HvN<XP{GU^HBIt71*~9CZy%$
ilS#S%zjLxCjf@{9}t$ZnjZ0ivM^M!TzOTM?+4}wf9;!xwopMbiw!+L9M|gKCkM$+O2w^g`#6eIf9~o!Nw`uoE-DGu(Km|X>j+xjyWY@`l5m)TC;m?mxb<7i
c_e<KGD+c|Y*%Wq#nHTWS<9d{&BxbKR)Qk#`PpJkCjz;sGXXf4%J6rFBak%u*l10i!i`iOnf1(Yt}SYX&NUY?@Zey^Ckow@agLsS3CQ}Bynd@{G!UM|FLJwZ
AiIIssu80TuSl+NcbC{3CknzDSnE8PbT65NECkh8AFs@@fqTFQrG0E2nIf3YSY8r<?->*7C;7bPk4*SG>_sFIjBWNCld1>!xvw&_KouF;?*)XPHz6KS;=kXm
C;C>4axBx{BrLdM@i;3A!-)a`I7DJF(z4eNwj$+$5_;u(mm2{lC;4I2HoorW)Co^&6>!9ZnRaL^ggC5o$xuYMXe${k*7VO{*~S^4Cjv`>1N=0&h4rFADe>5b
sr4_`KC&*6&QswDWeog_NE~s)SXPmJCkB5Z)|PPfZ&#WP-t$gFb-L-`pBJ2i;d}oLx<j!qqA5$zHo8e@CkVJITx)tbr9$@jQ_pVcT0gt0wG1=;q)@qJ*VlT5
aB(OC<f>n!C;6QPjqEv?B_&%X%4x=d%y?TZ_rSE3D}WFaK)&Ax=3=pf&C+a0CkI5d<j)&gtRZMg<r26<UTK54l37hB4yCP>D*zYhAB*Z>Jcam=C-=QEDPsaS
b(p%$Ur?iKO^T1<0H`Z|B-ebyXeJQ$#unC`xLj~3C;F%jgdDoMc?XHQWzhB}=Uf`#XsfS&Lo}M8NmJ9<2nd3;o}b!aC;BTxG%7-0;&#B?MWd(8NOwBM@RV0s
3O>860JxLzUXsERh+I?&C;F=61E@2@+-jl842<&CTOgC__O-06%PRYJnKFT3N>#4DjEFF2C;uuHIzQiZ0kQJK6jGMKde@15UI~&tgWa6?FZ%e?%zhv|Q25Sc
Cj!tPBj1ES=4AfA-^iTu!Til08Xn?(np>rJk*L+EcVy(uBM622Cj-EghWm;#>w{(mi@)fVU3jFxfR8JU@n1Nqe2Tvmp~q>09H&UACj^1I%88PKu4(zb4@caD
Nat^-D)|(rHFWQO|7IvlLFm@vY@IYmCj&)F+G*Um09|9a{kopiO>533hs$oI6nwLo1*_lVI`Yo2ZF~Z@Cj|4Bx~NMm0Htmz1&Julp9fG+(!zO+(}Nr)uJRs|
(dF=Q{~3g-Cj$~9h&z(3(+udq<HjW8Vb0!s2Q&QSuD+va9Lfg|35rteNByl1CkBn_;=;Yk8cFKZ<A)WQi5{$fW>go5`PeVOgm>mo;?5TyLL{<DC-!cl<e!)0
8WN;0Y(J&3|8s8`bQzvRRziO)z7{)eTy6@*)o~#RCjprtc)L6w>xmEzwZ}deN4ksf<a<l;I_z`m>(2*oQ4nkf!%QEEC-odQa-~(LiiA<}t@x{}{OLuVa`=aA
U|sG@yO@(+HPRpc&7gAzC;MjOdkPkS2Pdrr9Z7EBXXI%O+(YcX{Qd^EijFy4j4XZiXU#;cC;flj6n;eb`N&GP3rBm8`XCBZe!4=*ErVym{jvk{1Lq7$N7m63
C;ScRWy>{V#_Y_yX9VBx8ugJ$>4b=dlu%PkXd%v;|MUr?Y8?aPCR}(C;Qm`6)!jh^^M<kulV*r9M|ZoyB~`SN)BH)2GNZL`zENo>6ZQ79`*(6`hjK}X);qm6
)WVzdU3J3Do5IJ>`SIr}yN0cz6o}d<0!4x#KCh~0!tF;D;XFW%80zp>UiX?xu?%U;2{^aqdP{9LQA8gn3IeHlM^{SF^(a@o>64uF=1~z0=Pr3e-@q1=+jj(|
=#F3|?C-@V?%tGS8b{dlHb`kgGSGppZ9#zUj3_zAf3wl96!7jU$agyEHF>Zn2cw0+e=s-m>%V33w~*BZ$M)nn#Ty?w4*h1SmApJ=Dtg9QqHS9z8GTqPad+zb
Nn}Zx8|39@Z2F(5!b<#CKy&9a&k&&PT)q)AzVvk`3GQ9C0j57|{t8W|1=Iyuw;h!AXAoZy#l8G|knY~1+718R#+GR(0of=CpRQ(O+PyIH)H12W_kGEd=0ri+
Z*mXIS?|$n@P6x36nLj6@BW0T3o(``C4NyyG=q)s$QMt2!TaFJk>5AoZx;zJ$|*`ZK5_gf{WxeMzoHU=4NltE*slV!3>vsda`TzI<YY!jS})p%JjL-#kv#S!
@w&RtCBl<;+Y@*RiX$2&c!9lvCCVc-?ITvCos;M@CCmQ9BK!Tz)1o;xCX(vorj*8}xl6L5e|#7Q*0_Wm%?^mft&`Ct0apN2g2KTlE&U1V2vTtl`qi5dVh4(=
`$@-GaARB#e0y+1CI5LGByGaLiL3^!rVtEzH?2}h1Jm9q;ppokSg5|78*}9sBgZ8Rk8%Wpi(^M!)Sz`>U0AhCene=D($P~OiNk#^8X@J)OM&~CCIjCG$`-|7
F?VtI^-#37_XpTnz2dhRh&v_2=~I8MO&!p<&1w)P+Iri)tBY^vrKj3!e6*AsO?{QVUeCZ0{>R4i{HO#Bf*xX#)cz+1zG@|Kjl*>uw^l{_SrVixa#AU3UXMY3
DIwX>@?!DjYOQZO<;o}R(aM2486jqXB^?|*wTVrvg_h}8ofO?HX)q9Gj`goy>a|>*FA68-R$PisT30jBj^a~SUV)9}f}vFW1yzs5vZ~O0zrjgCIKNOCkH{zH
?Gm@ylA`i5Lhz%!Igo22M%ntZO9!Z=0T3d$HTLvDE`*{KHJ2yq-@iOOo^0PWy`9_o!W6F#b8?o(yUds+<lDS%E`oR$YT>Xn!!;-JZ=|4G2qso9K|B_AF;-c3
bg7-9b1bfJlVI>&B0|b)NW~p}Kujn1z5~G_&UeEMhT_UI&XG6);gWa}+?;F0e_g8JM^hd_ZXP7hLh&d0x%SZ=bzgh4tf8@Bi2zm%;O4svtZiN@njvm`xJ2Hr
J$REadRZs?Bu4ZhEz#gX=d-O`WeeU&{7eplRH+8@Y`(<)dw0(bmz=Ju>!>IEVE%xsfLdq4!1iJg{^5&@J50@khyAfVQw;lYq*g_n`MkQ(bloTYJd7(`k4$f2
_P!w&g6jF-E!9(4&zsVVOXIKHeWE*IvN@i|?T{z^SB&}dC)X0DB;`7_U;LICmxONwLq}&zIdy<GDw0Jo`q90Mu6!r`^L}KsPK(<FX)}JBpoY5>CYg~%QND)7
%AFfphV3SOoge?FXBH>^AL$4qV(-y!w#S2-qVyz4$$a1TAB=dYn!{^Ex`}D00_V+`;zTF@b<|WC&gyq<YN4HRq6r0wC>odSfBVY2Jz38h{bvqS@+jRoE?X!5
;{S=7wA@X~OY^@Kl(vugRBr7-YKf}$F26le@~AHKVIIrwW&S7r+=fnUTLu<M1OeeDl)+pVIASe(%5i*@b$7o63fN2;HRv4t<oYN6uiyEW`c7x$7DUUpNGmsv
sVjrx%o6}93tW$kFBOs6{-?GuVk;;9PL8ln9-8}wPgGjv^m*;60L{ck{uegCiW#z8l4B=_)8Xz#{uw9z#V84w+4HV_EhU^~vq=^<;#C|2j&|d~KVP=mM$t}X
7ZC?FE~+Q}tp7*a`Eyk;i7L3p=aGf4$>3<fvmqQb2tjjN1);&>=?$V#tVSpN=Zjy^n#U5G!*JS6L|Ol`KiFqe6)A~y4y=DtgHqHKp1I4NqFg8Zl9u887i{i`
{pLUJFmmf)^05q&C{b4e`q>`NTY2eyi|S&?&S59}(e9f6LT}aceiJ-O<c6(@ev{3&+oF?>V+K)|24GSg=#e{w82~5ytvo{So#O4lg_Z45KHq3GlOe8My4;W8
cOcCHwOD-6(=cTXsWK<~qU!eJQ@mn{g(tBWe$-mi{Hw*lh<*8$bU#HQA3#d8?U8QTqGc!gFFGV-uB59%n66B;<v?dB$Cw#Eig_=52M_My3C)F>?NUNroV6$U
m764wuV6ay?Wie4rWylGgc&9fvu(>|UyVX}k+V*5{q%IB3qL3K`=LHtHgt&jzKMc3I=?f2g4cV^YmQVEc!96kJmPLd3{%%M=Y}WslUlY!DDK`?k;$a9cIom0
H;~o?Q~6m;S2)>&B04axC8SZL-03IuG~(=z!Ugv6sEyc@&1(SdrQo@mv?aJOA-u^5CY&-!gJwh+s?I0(XX}YQ)}P12-^b=+G89B8&VQ#x#IF!=)2v)uek=R_
OmTRkBz-3bw$fKu&;_p?d=vIEy47bBBYi9*=flp$s3xehY=LKW>=To`Fv}+l7?A&<c(7H5h{tM+JbpI=5Q+VNeUiGE+!AVHZe>HAr<pP593v+IJk!^(J<t4i
t3;)mE48-X`eB^$<k9%OFfNCmeHysj!4PIo31lY$i=L8<ESCG-inO5|0OFhf+qddf0AJQLJ%_$VPHUC26V0Vs^E4;_9d#L2Gx5Jy<1<_}3|hpjrwb9A!M3do
)YjG@qrx620>l7cKRGAPt{o=a1-)hjr@^ZA)z9DVRjva5bQUeo>nNCtvd=+?wemI9o4_dkey=|`c+mr$tY=8-M1GYa9ulm!Wr1Fgj(?x1FCg|4#4ZY1*$3|@
HO3#qLs(*#u>Jc(6WtVF{@Txt2*7L+=`vuiR;zw2Rzvp1E#6lr`>uGk^R?9_mj$fVQHjVdxnN+H5p5uVH_hBh>K$gnI8ip`aC0~&L?_@^mJ+yMt!GW3W1NRM
K%j%m;U3p0s~-XITUB}>#vta?DK{qkVGQ&KdPm)uG&WdHlUNS|cT_A4+2X;D=fjTd#cED`wlQ8Et|cu+JS}#{38t3SJv1$1pwi82=JK~hH;}tMJV4=)hWaq7
>z!dG{oqFbzg(t0C^}Rh*u1gOhD4^i3w+qP+=E^!&M!g|Du{$G3M3h5B4nUGsHCF^u4>`OOVH%@ggbt5sU;9YSUfG+oNl~Iiv1-1#b<E6IZ0X~JRE^SHal^I
IQfDEoJ*ZaspmMW=+bbl++l$u5lD=pT|S1fcvFV5g95>Wdby*h6BI@6wo{E`_5mwhd$I&0{;=q*{X|OY2^LdvK?mZZMQ6Rnm4<4u;&u6BVVJ^wIYTQV7R<T{
;DwEk9!NETgV~gZCAuYCg*9e%&Ow=Lp;0v&&r%}(qW;Pb(euxyo}=LePNv>5tq%VJ9u@dcRgc*6&?msqWFZTp=@q$<wSe0h6Rx=X)8j-2pz#ATIu0$LFH=4b
{SAsB82I>SIRyW0GaoAm{We|R=$6Ew!4D$g0$CZ3qU2&wA^%Fn(Mlfr;g!)YFU(=t+3s4o-(7i&6>;cY2(g#;A1EN;k4KVM9E^5U0yyQIJCX3Iy<{vir@gIc
%BxPZgbjHh<&Xdv=lE`LQUggLQ!AUO2gwT~9)osfxW~`@y1HHjAoVjhH?eQr5R-a#r4Q8;1{iE~4toBh5|>E69(s_8!yx*onY3XGmK&-kIdU3wf>7Te`#0md
2~G$;$f+dm3C$q=ogTKqEN*ZOvNW_VcX&)MT~IJG*-Embjh<AhnC^if{`TVZ;N}V*PegVj!Lh_iV-Oq&5C!G`kFrjrOOcLRAC%rj-UV&N6~IDJh6^=8Kk=Nb
GmBl*qI+Cxor{SaAJHR1@+i}mwN5*Gm6j?~9lOv5na7(yz923jUr_C$AM1HfkECP5T4e}SdnL>-ZM`!Gn?|SO-$htKIA{x&ANN_89wFD(MA+tLn30SZD|a4D
4<ive4a!z{7pDb7AN+cLP+V09`jrEdv@I-kn?|mC?t&%`siKh8FV48(AO51=(>~2B>+a0`*R`Ni<%{r~%$hLsAAh{7=jV3*9)PRYB>pLUfwtr3efwC{wtqsS
bZqNvq$VW0n<5h))i}~1=0auOd}QbRCt>KaVyhm^lz@KGU)Jy2TvQ(ODjb*LO_5Ov{<2c8SzZ>?gfu|?AZ+8zo9nCra31`_G?@LrTPNoCG6J&#E##=$!T&ub
DBLbxY4~F-9{**fc=4%YA~WP=_u%PM4L_B$?ukIrXm{F2cV#vm?&hzcz1EF#n?Ofahj9WFqA$!XCHQxV@n$^*5*_+oS~)&)SX~`7AEF7ql?t*e#@GeiZw;k9
Q%?&W_JwOp&G=ed97R|-Kff&2roCtYe(s5h4Ksz_WgYdvyEqT}SBKN?y3y^wJHaT9=jA1+@Vqo?F}gGz_rLiHiTH3JF!QSqJIpSS=ewb-iX?f1<&eN`4ITP`
untw^Z%&Vq((s<?!+ONIcuFIM^7o<PoOuo%{Ls`GQWqn(gGGPbe(MD(|9YqBK?54yfUJ@mc^&><r>V0Tn1kc{4%<87KSccdJM7S!{tq)&M{N@w|3g83qAPtC
oN~DBvl;<D_<(d~WdcfHf+)i(P#m?>zzj*^n3EIXqAZ%`diueo&ITb)*-mt3w+tNTosz*FOb;XQehuS9ME_m<F@NjawHov*u^MC?`Ki&UJ7iR+q4%s@m16Ra
=O#z3`odS=E8vZ69R86)l*n*S6gg)|vZzzk)pWD-rRtFagUAp2*&P2y68&@gTKfBL2C!soeAAKr%YeQzY#*5Yhs7NKEf-TG%CbYKKg}^aqW>gxz=H%?xdM2Z
^olYZ|0X?@i(MJ4zgRTq#6Z~wKK&oUNO_e!-Zg!G9REh)3dRB0;u9sNNFVOg!6vk8NpWM?XAYA=3LO7=KPXndzPH(Mj6*XL_54!C*;+@m<MbITM$;Rq=+ccO
J2G5>dJBeQMOQQSns$R)PITdTPK_JSFA&3F=h$`~+NfC+OI#Nh(b(uJj5!kJ<x(5xe9#BI6UwSt36^fKd;s59qmQ1oH;(B7@qZijQaz1{9rptz!{^W@u2Rus
gybV*^!IIPZuA@cA}z@L@=G*DI)fh4CEkO++~50<l=(CTVb2@>_u4gs&&$#!<8(D+6$_ed6)@a5-|;r04UQV#>=lWw6L{$F@<z4}`!qO?Ax-Uv(aL~F_8JFz
15~cotT*$Dwf?#Nj-q%T5ptrA@0JxO8UjIQ?r&H+gulhAs6XO$7%Ks)^g+?^o)_a9`fo1|g1Wp-IRKP{71zO*c38$(U1v6_N)sCQr3q)_9<Q<b5!lX??J{E0
2(s&So!S0lZ5sJbdA~o<xFelnn>$rUQDPP}C<~U^*j~<u8vI=zJM{Uk_x>>Pub=Ib&T0nPLD>*VRCfOw{_+~3ET$jO$&*EI$Zyf@bS5bctJXL_{&X2nf-(%s
Y9br%OMfxVT|E_J=BF2fO>g{28UUlzev^`%;Oz35GuFMax#0bI{T|Vhbd%Z{TA1*94ztNdOIj?7<|^lAt2Z}r=?HjfUK#GEK5Nr%f5%nbdtZ$L&vn+7^OL#@
vt-&CrvvL6j<nb!2=J-=57;2-Qaf%ml~h9cO&Nw7Ys9noXQp3<MN?eVrf7K3CHC=AYFQQ;gO#bnk3cU6*mu}Qp3%T_d~Y~n)o@mNqZyR@1`v6ZFJDP8xY#=S
ar9$3A4i$*lw(jCuBt*jWQZv*i_v&Fyv+O}-a4ra1?JGYof*iBF1OFLMbexizvyG6bg%~{SfRh^;s{0=-SL&*9>~4uhsd0)6U^qe>LyD$sC$?O`WfwBG|BKK
uVkW030<jDsGw`ce{E#Z;yGIx_YTRr@ZGki`L1H7i={5U4*O7o5w8orhZ+2B-8PnKtlP+iAKOMq2M1pv+z`MNEvdvA{^Or_s~(pkES8`ue0BnaS<MV$u303f
`WUVU2#FO6;c?rb9*Kku1G4<&6fW9+N8A|JQoCM5Z&0o(QVt~ERa7-`3GWrNH=s2b(Utv8i+&ow3eIXyOV|LS8KErLkfKxP7{*MrwM{C{a|*)(zqHrW8m&I3
4wMg3xERHoKZnns{1M>TqNcLsk1=FJHu3vjtw|Wp$Qp052nTb!IxnrD_={sWrM-y?zt_na-IaXN+b)KzC(=gvZ5pMgPO9(PJd@Ho80>?=ictR+1F#RhlTSi4
l|;U<ALV{m0T}qE>s6D7=xc$+ZGU>}awx!ACkP|RJ&zYKroADs=ZPr>Hpg|fLc25~&gJJXO{EwEWhesGN6rRXK3ex!U6p1jnTuXxj2N^S1Uz6qu-@FJJ&eEb
4w>aj3kh9ZiyIUz7z5-sKC$T6y3t3G&Bf%foBz<OEN;yvKNtf4U#I~cuG>e2$*3A4fX;a7+Op`*K{gly2X5JD$@<-S16Zua;XXFQ|8XJq?bh`e0X8%=Z!}Lr
#rp`B31vcoz+||`Uh?P27yzNs+^32Q=g9Gd#Az1hyq`rZ$_8kv=od!83mFw`tAKELDwK~wkX*v4SAkaSsTUWzu6kbgXLb5lw1OubY88o)8FwY@1{Vatsz*76
U@1W@yDe}wy6FZ@S!+<@P!@Cc#gVJl^4ece=}Bo#l~sM~E(Y+!7XdT-0+PEg%huqh(%myV#kC1bNF1Wq7Xq9+?xHQ1P+Lxhi@0$9ou={KX5_-i7Xyx`$!hS0
#<FdM(`@$$xfodF#uaOe7XzQwO>0~9+N(yOqz4w4<va-lwj3s`7Xu&Vx&w;ePkP~DW0Xj`H>yBM4unk07Xnw0gXx0a_9*xOy&VQ&tzQh5*XbvL7Xg_naLHhy
*yo{`Bf4Y&z2U3QhC!3B7Xbb5iwo$;&`a_dfrr|~lwb#5YgH3d7XXw1D{*U>lKoz*uh0k@sp5u?Ia9T)7GZh81*Y*fXg;O7va6u!?2;?jx7x%ONt3ppV%ofA
vS2N9GMz16WUAgh(;gN(p)8*HNcuJqZVC?}*%3gH@l7DTh!!#lvHsX~J7>#c?$Ls{ik2Y~$tN8B7AVKHT5<{4;eLO#>E}R!y{2E@LVfub9{RHRop;vr)YM2&
^JbF>$b`E+o2wQTAm-+)!Qr;%dIM185Vq^#$Xcpsm=+8G!&Sl{plh5Z64-5@trYZb-R_?m76hvKd3n%<+LPwKTAq42ktv^E4O)2>O`J%d5AuQcI;}zt)!Zv!
{Mw$8nil>8IcK3?Ke1ivPN0@}7tso|CP&=L7X0ds04HYY4gHCIcrTsVidqXqj&ijY{K<(^?%zoefH{(_&^^TKQAyrVW=0nMDFF2PQG)#=)39i#>AoaiQ^J=w
4Ho^%nxSrQDs*D+BWIS3u^UL+*BGJ+7XEHe{K>z$D&AO}JyTTZGG8gxJ?mW-{{w-r><!F8YW*g_WMKmFRqNt~+%p#cb_eI4n?%@Ti4Zgr0$0UZ;I)-1F%`BO
kArDxhdW`8{8rBhhTWITno-pi*{rA<EpI1X8-Bo#6yKXYsc;aWQ5Eini}6<-y$%3zH>Opdwo=Gu7>+F!_|bRvgO2F5+Bwq-xh(N3tpoZ0P8I#J?^1f}SkJpu
eegH3VYW{ytt+n-nK1bioATo@>-l3TJxI+KsH|Ez6lQtxjpKb;%q!4f_v?!OwqE{=L=^y|wM|W4C|+9C$YiD1hiQx2Yc(<z0JcWP@G*m1=2y@Ll%60-<SAHc
LlpqP`;e<xst+x=Vpt}9oBO>tf>eJM0J5d(6hqrR!0xrq*9}#>%>U~h8x;VR<)>QqqGW@$@OqBj3~eFx@&;}cYkfamVcIGPN<fw>lsp<GyK4J)6h8G_<riJL
$R56SXeJ`Ene2pcFBBDFnG>^Y^OShuzN6^Tr@}a8H6|4J58~k@k@^eAUQC^nk29XQ^q;~M>6-o9)%o+l%q*wdROIGx<#{Sc6y#xCh`mPL7Bjkp_gz<9QUXd7
M-=6D|0#Kq6A}-8EnwBu8(Xw_=q?oMKQ~%NAn$NyX+P9+PMqY_M1q?X@PcjS!`tf8C{&3<WM7A_#bCI%6!wRI>9?_brLAl7I*8=6>UI;~uN3=oVW>rI3#5m|
Tl0Q7;_SB$?`0JJxqJ}%^K#To72+5i$+&{~(tB<bN%tI{Qx_bjQN;`~uq(%jvY#Xr0NMI>r_Aod!RAM9px21gIS7VZ6aeWD%@y#uxrW~gX4h-1QMfgO4io^e
6uX=|%?TP+j0mSX6>Dh04;vF@>7Wavv*6$T+46L_Fx}@UBE}OV45Md*WW4JFO>2xx(L!sT8=MpP$Fdh$+)strw$9t&;90gGQ>_!{nl99~M#w)!$nOhDhMmoi
p*$1hh&*3v!7FzRL*A=L-_r!OcA^vLr%~eTZ2c6)2~^WSWaujt=@}F6&THw`prZAE)~Mjv1N<azBGeQ1;g1XRan?whs`0}xwGV(0LCq8VaY2P#dI;hJXdLn2
cl{1hx~vk_!%5t1cylWw*!Z^2&|yw#;u8To1%>jfCE9`Bnu<W4{th^+#}fgGVf3`pJ%?Vm%md5n2dXd&GZO(^#v1@(*1irzBQQRft=yZu$rAwif+>4v@xRFG
GB$|#`MEt&CKCXdI2*lP2NNcps<6gzDQAj%<q}GIZSWHpDw&{bZ6a*^`x?^X5*lx9A@K?zh|XQOmz3NDbSX#@1xBs{gNpYnE_kbGiM>S{gkTc=gmZW|^lKkH
{WBA|Ntp$Ce-iubk8LD*a~|QbBJP~EH5yEl68!yvrufKs?G|`1c>77x7e3e${)>cBoTNw7{}?N>AKP?>G_Db>{I-|RnKC53WcR4-J|=&&5h(j8fxCT1qC+)t
^SL$yt3VM+120he82yORi(0ymZ!%lJ5kY@|6}$Zw{$wSCM>4cg9l#MRz|;JrEDcYTt9N}GB;x??5gBdFXEKnGsE}h$YfQCy8Wj-?B)endQic5Qg9K;e8JIH=
5e3<f7U3{A+f6z3>{t!_!`=}C1^1D}O~GG<c7lMs5IpE-5dnOn<1?<kB{?*{`LrvxP4W={t`Q<P5onPj;@LsyDQL7F5HSGW-N#(RPFON22T`p$@DTced>;`W
*|W{7Za4h#<8%=1AM=P~e>>i)#&L6iE8R;F@VrVxD_#cia&*4NbyHR25c`$__ueP&p^Q^W-%o}IL=XdOSe--!Ax>0hD>n^lFt-o|)U71edaqWUnZ2~>dq*4)
1o*I0{`6@l0J_*bfm0{i5CZl|UJz#O=*weS2gOAfB@h7-<hhQFVXPn%d_TSy-GL7X;9=4M&t2%Ta%4uj*HsV0p1XDs`MeS!2mkxtPP7luhOQLGql>RO+ivW8
KS~eo)?tMUW<)yYKj=~wsS*zX@sO#u-lLo!Tx&spuuBgH2Vkb_uY+5ny*yN{$hQv!6Ow6EXJ{=KpZmeu)Kd=unrC0RD&3xtU5A&Py~qwq^F$Yo*u}9?{-3^J
%nk!hU^AX{duFt_+|~Zy4hFDVf20@_bZbCDy@=Tk1KSqx_8>2CM64F_#~Tj(-JF#4PynD1zTgG^HxByFUK9!~zW87@cHY>74*gs4&U{5cJGWBwX5_UE;dQ_(
N`6r$KMVk@Lk)UUFd#2~hn>@k9*GJKG8v^+l7cQUUsYHuzzl~fu-XIpxHvd#QAZ8=ZlIb;**V6mKXgb14g8m({cGF<lo>p!7R3$zmQU>0T94=VYa>+I43m^^
pxcYcSn19{{tVgC>h7tk@*98y<+u#}GQwx`XPGM+7w2XS`KQxT-mw%H{d-YO3<2h|yeDe|U~6!xPA3N}=A%D&K67FET!%VSvn8I${UTpoD;i39#{^=)8=<11
_#elO(kBN<S*XNxR-~IgF#J!HAE0j}ar(V`z46!Dig+XFm6a{D{z-H|)F%fFB>8XPxdv@O%K+l4tm=C+egD(dl@@Okr>6Ve5q^B{4kqL}dnQ9L^*sA}9=#bf
{4E_Re__X-71Y1wEoBOFCT6jyj*`7}p1%6pC#-)^fce<HL9?KE+7-!x^W>%RdPc<SH)w+{H8GwQ7RRb0#5(doDE)Q|2hT~pv7%{f<G0mPYy*wc@4WgAfQ`Ph
=o)B-0v=v1xr`nq#whqS`A|~wz(LEIOvdc{^vgI#oQ=@amJd+oJy=nYdUfa*#1|DGE%7J=V>zcHnlbEE`eGSVDrm&vircQGU#Bh^F0&d8MRJG91*<inGs<Qt
|2Y6M6sFEn>9DX$wmBc1EFb$F$}@KH`^56v&5}=agzst10zu=)Cm|mC-8`{r2g8shlD8D++nVJSqUrDBpjw{;s}<#B$s^mguT=CdC;NCeiypW>%u^_(0kCNS
O&yP38gAtvpZF&mD*}2GHT>>WuL<xnCjg7VK_kNw{6fdq3q}`)M35Hj$ORa}iqj5My|i+bd2RhJLs{L)Ch&GeHN)+B>Z~zn$xch^z2axn#BuDXb6J_bC@U?n
%iLA?r@=NR0jQMYiSE^XsYz}lS@WBZD8UBo^cREx?&rS#(GNgTeyXcSZ0{w~wBLljo(f50gsu-ZpZG(r86tX5OY5!^Zq&2#5%q&P6|hq>B?UEhk}b6)FU_&S
4BRj)p`6gnHP>{$$6)_yONrTkE_q)UVa_H0Ls=;fky&<7Cs3BdYdju(Q*N@_F)~Pc8S~e1Mv`|m5DqmcBpbS%Q*kcq3mTXv9;X<_teJ*EQRR$k!zbQQAWjaF
x^KmxWF-6_wPCtWP|<cGKhYH+Y3wK1lG;1Vw-0%fTkeq2MQv06>)0d!ht1HygFwA><q`4u)YJ&MKQo3OD(?#TNaKHH?Y}J|+|1Y`?V00^M4_XCl-%(pq5PNk
U#+ehv<#&4eOIqndjW;r>$LbI0)1Pp;aWBoT5|SXNM50;XT<-|$Z|Ma9k_>mTJVX|r|2&tsj2R_*tx|&TtjkM=N4!QQ21W)oSM%bKoy_aMi|3wvh5-Z%nX1p
6;-4k2n!|=LY@K;oB7a4mR|{jSs*=TYH~MQaw7g+@`zRMy-Lmd?{Y_53i`GUKq``qdJkGl7IOiKem3$7Av*ggQBQq;V-ZFWa~UnDC}dW)J6ueFrTrR!?*3QG
Zq*_8c%bh2n3u|T<a09(Fat6v3`QeOHW$Wl83GqrX;^g1Apu7lvBEQcvw`Ro+CAgOvw}9R`_>IuSWvKz-UxbV;<g~nQwb%HKALn_8#{TjM2uQ2T|%30&KPHA
U!-l#wN~;V2;eJBNYe@NF<SQzB(sN}T#(j`Q2@Qd|A6gDt-K}$ApSHI{G>`*Qa10l+l$c`oZ2A-N{lmw<j>J#VkK0bejjrYV>~PDxr>tM>nI?L#!lerMP4P%
r9_kOr;r~y#2@6#AS`S+IXDK9dwh1=A4!N5zg7A%O(9%FBsNKZ`5y*SwIVeq2j#}DhreuV>JAE-#)b|%S&2W1IhlJB93TFN0Vd_LTMa?KNDc>eu|%iM`~Eti
&a98f-Kewo#vWG#qC)m6*O#6HDNQ8$;;YEgXSN0{JBAW<9qkJ19_u<pv5fU<NqiQZ)NADlR4R}%n9ib9<ie=QY5am71hblvI&Sed$RXLd1EMjkrZ!)e#Fh<G
97F30LxLXu!k5ez2bLpm9VYREO7Gf8>&_jbz&44l#MxYe5*<DJjW@sW#*4;RTpe!Yf9}6$ju*Lubod%227I0!=vK01YZ;tgY>BFWuz4H;0hi6{S=JPI_Vt7J
TO9${=h3E4D|i$$33uHE7Vn*JFGzoiq#XMPHTVD>{Xs1+2tZ!m81QijzFx2OVtE51u&4QML9)J;GaRJ}pt9`GZ!Pf4(h1?<(pNrQe%x3=Yq7GmxK12|3C5as
o=w}9ID|`nI1wug9DnG|GQwe9vkJN#;cd&9ja&y{y_qxT4Bb<iA8Vl2P&;+&|0J)y9OB=vxJp&{YOb*QPF&c64ALRA(LNsryz+I!NF4Qg0j4@nHCkJVx}8rz
>FNx9UF^^YU4jv`eJmXK#3l)j8HE0KNP*VK(ZGGc>O8K<lfZ?TW@qah{M@F+dVp_dP<UxHxgt>U2v^k=w1oVSai43A9R4P*@TeZ{QN%35SNL1C98)yE*AWI)
k<^$6{v7`z8Lk)sVG;U<_&s-op#;(~Jg%c9<Gb7{Z-X0$EJ2KvpoMnE9{KMtsqoJ-G-Tl9VFzWq;ItdY1I8(d?t+`aexaSHeyxM-0OOqBwF{w{iiI2D;tI!#
w~a#S>7v&OS^|a^S6E|rct<jUk<=UUqGmqWiOEFvo0>o7iZenZ6+M?R)kM)}lYbld$Ma6E4MXt8-Y{h7Ty+h+WlT6*CF3@#x#1i9&p7s8d@=FOc+}#=IEGc#
h!@$}8?Um#ufH4qcL!xrim|IjzYwHEjJ2m*$ZGB-6Q5;d;anU4HKSHRuWgs72!mnlgrVM8-tZOL!T_~{&%GL&KP^OCear}AzSqo$9qp<6bDB`{2O%wzcN)y}
ewgP^FUy4p`S>=QCguf!f5X6X8{-%S8s=^mD$RASp##BGDMV703Vn~|s1c)J`nI$h^JH-9-n_I{VpQxj@^I#Kd6oHX_%iAcklY&i!yR>#(orv@V?H;=eStkH
A$$XDwY9!7T^juT9{-6g;^7?b&MraQ9FL&rYd-#%D&xGy8vcnrzf<G#^jQJ)Bj4uz=BEQTbERvTpZ*{k|4>+JG;w4Jk;0sVZx%i}tc2jon-2VU<YgJG2KB@I
p7^|jQ0a%UlB9zw1$u9r&xLoV8QVk^v&(;h_H?AUO<Q|GTK%*0nmg?0>9HB_*K{EgeDnq>+*rz*l>~+J!-3gq9sIO~8TbA3ZX>;YUbbH2PzH&{<9$!nSJ0{Q
&Mg`IF`2NNpLI;M03OF3#rwlzejL-!2@{Dc8U7@wt94mxN%*=t%Vt`Q-SbIe5eDXv1t=N+AA$OYA$8K|C3t-ubK0#K#4!1II>mYx7?i&*Q(*jI`SW~cszCaK
hbpsKy9~>sjTp`Yneh@f>9iU@K-9~QC_Dpw$)xvktEd?0x4gX>yg=sRiiYse*Ak9Tm}PhF)w5w3^<X+S_mW~o+MAIKv+t8ww5X^j*5S?G82dEIO|p7NWd!l|
&}$^DC{yZomyD6*1Q`9{bEp7P7O)BUB=1?e?z^kNc;p-{(QO$2A3>MDMVHM|cxS!ui`1BwRWRjImFcS&pW_*(C&L<sHmvfkz%aUMWd0<UjQy4u(Pmec`L9*o
w2PyE%G^Hok2rd)K7SDx>uz+*RA2dEwrZ~U_PjjSlVR8xi|qjy_Dqh_2;q-q(KT?xm%(gBD)2$TX7v&m`@@GujpMG8d-z;DGn;f8#PxDE^*#a@{tW-LzyCZL
bcG$}%PiIsw)x|rzb&{I|0<AQI4c9^xdSyRl6m9Ia4Sk+b8__-ptJ*uR^00fFJwh(aStOzhs-2cZgCdah~7MA_1+tD0RYK&YzGBRRI*P=u@>(hJ@i|;3M<VB
3enF^%1hf?<gRDw7WuQKT~O{fOVhIb-lMDCk6}$b6^JPo{WLol!2MGWR;2(oz*o_qvEJ(OPbe1t*aH`pOQ1S-yWdp3#^Q38Taw;jq89&lLI=3X!j-LAT77rF
+c#14bSfai70MCTL$<|eiW~5_ko}Fl?3YMCfI=1KwJt$cxbs!_2YoK0qS*!C@LSC1751Iz&ulDUirwxvu-c@Q#caLyhrkv4oh>%GcZ?EKu=9r*``1Y9A;?C0
75;pGGp$Izm`EE_I`v%4vE+s3$6yuzN(`BOCFj&Ts&FnIFHr#qEcb?66wK`ea^aztJ_?+yN5f^DgH+dtdKBY=MXeBy*ctRgV!5I?9hp+f{{$5H^CwFp+ScGE
Hdu9v-%iW2s+r3a`nz`gGw$rX7t^jDF8KS`2k>h?6#o@QqZy~YV6SReQOB{|II;EbDir?|4Vu8^qHX2#(;|D#uIYQ7k(?9eelHE)zFSA)d%;Q5;zZw-H?kAh
$t+IM7QU^}3(rk>Tt|oF_rDYV@;l^LxNU5KQ#}md0$b^iC5jXIF*e@Q{a>6_bm`sE?4IOg+1C>RGMJabLctyh0#pwH76}qYOP3S=bjEQAK~W~`?Ddgq=|NNp
i>(rBKcDU{s{X3IAFk2ggh-JBZW6CAlxQ0XVhC;9m7BYgM8c#-5*Ycf^N#%W048VRWq#|S(`bYe@eW;_YUuyhS+1k{D1{|{Pp%RLA2w{SrGw{@I@PXtZE!Yf
f)f2M)Og^XSP0t}FYBZ*ILiga5&=Nqbv`<IE)RW-Wpg`VPlCu2|4IJFO8EUN=WB!G7gdE6o%s<`UYQ!BQdBd+TGb;E>tgLh5!rmqt9bau5|42RA{<Xt!3q%&
44zY%6u99H^kk@r*Rn_Q5&0|$p^*oHN+Jo?e)DmV#hnoX!h!#qkL+_WhHGN*(a}YK5&q171eIh^G7B0<mV_NCQ!x<$kY``t-nd<KrLq1=JD(e85V~s7f409M
EZie|7EU&s(hwd=%zCfmXSOfNx&biUuzwKqie1Wc7$_Cyr8J+yB_x~>1m1=ms=-#_kk=zdwbG3q5dI^_J=qsH2yjK?KfP`run+*bReCzXh;NE;`sjFwh1d_V
1Ba?|b9nhGoYzAr&gu^$(}?U`jP)r>cb@ZOt6vZDBj|!4`Qf)hoDKJg|5pzMBTW@=JKF2`QOSGpDM=6hF+F?FQP(Q=v?!{r%+n75pDD$2>{o~u8{050`7sW~
ux%gPa{alwS&4G*FAf)>NV-~X#uQ{{u3N!K4)=EMZk^u)y;&88*VBg%0@RbX&A}KY+CP)5ve*v)9$I@Aa-M}Bc)qQuWer6Zd{p}yDoP9b+On<<>376MzvaXG
*I6sV3JnL1l3kU2@;aL|{^9ry{lq&-jI?e0Wu)u4bqxTTO6nq1Q9_9mY@;X)*ZR?tM9!f=LdBl13<~3C%NW8z=Z8wsEDZe=q6MYi1OXRT-Iojitq!EyeoP>)
B|vox+q>uv1Ivr?4NLM12Z+Zn!FPK#E@D~>{&Wv_ldjZWJtl$*LT7uYew<G7NWKd8RvR957u!D2D+&Q_=g=LPDpYqQ3D^W(<G?)t_)G}{QX!558OI9|2+P;z
rhZI5tq1{j_ob$u<`^d%;Qi--50EMIyE)vbppYVQWq8VZ3M~2$Jq$8%S&G#UNYv3~q#h>(WJ7x5wFr4tNH@U25#GMW{-dSbjceg?EY)1bvdp<_A?XH06Ne||
pb!J_=$N<ZE4|(`L_ZgRkuKx;R6LYmEG^{`tGIU=0)Y`l)s!dI{ZrBoOKFl1L!u433ZV<_mU<=-45WlkqvKzezX@lwWwjmj`l2V-&qiiQFS|GhOLS^;Dj^~g
sRt9KM_sJH+s;btUm1aigwU{Z6|pDNGxWJ}OeueO6Qe1MTyHxwjGO=tZ%(9R^bXSSs1y}1W>I79d(S5=E)!x;<jsTD4ix7+X7t!Y`*9Bv3=2r5!XQUW&I7x~
n|DA>m`W$nk()zx?i2z#88YKT6cA(wy7#M~e71B=ZDENGtmK=Voo+uk$tWimEDKT8SCF~@o(#P8lj5_V(yJB3<{F(vFbfDP1>yZ$6@JThKu9O(OTRQ+`82C0
T<l8>a1GE0tegp>UNi#Q0?YLQGf}rWV1MipgMKFq>+`+<6KzL6Jnv+&t1JG6L}a^<2QxZKYm@X5+G)jv+U-SV8K)=n=4gLWUPyTWkB*AoieKHPa#)*!W+bgO
{5UYqJjb`qL9513JJ=@%A*-t_@YND;L_}p=7PSNE%+wvvugS7zexWNI-M)K#KeJ#iAIc~B(*A2Lrv_Zn&Hw=Fq^-&;b&YZhSEm4DYVaA0+&AmTUK5+kD{UtO
Ck$!zsrCmT=S;R2dbs$fH7H&^sld_hHxS3nsngQ`<7m0rW}zqi*(W<IJ^^Ww-@R<R8CRRwUc$yhKu2%9FIXm|`@pj6WS2h4nj<Fxp3qVy1Z-eeWYJC0O|9<&
+zM7Ys+(@o^Q3gC)L2kljWLJ?$OtF?WJy2?%K)Ekr>+F-H;9sK?m>$I(;oweLsP2s0G$b->JBfx8UZH&)g*}VMd`AE2JzrjJd8t*U_<UBe+!(wH!^o*^Z3Q=
@<8RZ#fK;VE%0Tvd$LT;jl~s89q8kK=p(R1t_BMss2Sr9X<CkPTyUDb9mFPWd<Hx|lt(R@au+8gXhp1IcxB!{|Nbdn5Y*(G7&|}#+5Kwqb0(D5s<`j@Kr2kO
=i#X$X@}>w(o))G1=PWS)1-X~jb^-5+tBXKCO9~p4^InnZcB(SeTh$nkTnnBX|YqwB5MEQ@=0EjbxL%sRj8&W$yV)pM#^yBBZ-M6d4F1#N)h4q(&reO>pd|O
(Sk&rsWTji$mJ#++-p;@%$ojN0`D?Wm<|XbD*0W2*|TL`zuGW5(G`b+=?)F=z$WA$d*cIa2p>~)>Mmx`gmTB_?EjpQ;=F_>u>B1$xrD%Kuprf*CJxV~v`iQF
{J0_^j$YiX26Ou2|E8YRQDGY(EzS$)8Z)i~6(+GJ@yO$-p_Q5S?G$ucKbirW`M7jUZ2(nF1D#p!4rRX+{3C<P(^)15nKxA$VvrXu;d6wW_n#ner;q+HiCj8U
W2q#2qjRi^loBl$uO|4wnjIUf?=5)g%C|jw9OE#lFGwnQ6Rv|rZ0DutRPOKO0&jsACIjW6rEwK(=Cg_y0(bTnR;vvHhOjzC%;JA>0ofxa+(bSWpT+09tSh#q
Cj3q=AJu8#bR<4<>w@S4qIrP#nR$v43T~lt?AdzTcW&Np4b5RD0snkIRIAFK=SVpS5GII6Z^;`kOa*Y&VuzNIn0@3~hXqP(n9nBu9q&&u0EYaA&@b3(bbkvc
lERaMh^kiN#ytONE9wA`btvDMcqRb`Cp^9r80L_}Pz2l}{vO%xoZOTbCwDB9LM-NGPI-ypXVNg$CjSapRgH4A`s@lZ6Yf&p;S^zD!6c!~-wCY(0|}s#Vm)Cr
b*;!I0ESU(3)3;b@Zl1^xhzZLu@Le1o3^+On5z?|s*Wz671Pp)%G4!-*DMfW#Am##K~1NMwU{=@ar;Bf%U@gd5kn6_)rm)Z3>mmZB}B{lw`_kJqX!oq`5<Ur
Y&4!&RmDCa25|)OV;IO0JP3@)yV51VKB81)fAU2^ipiFJMIJXEHlMyFE7|xaJ0JtI&zqDBb1zlyB_lbh=4_ZhM7I48cIq~Fh<NbYO>lrycgBCy<~#r;i)0GK
!%HRKhq~t)FSNq1J)M1S1?IH4>m%X9<m-DS<ktKw<`$(NkT5p|B@zdnIQyJP`KDW6BT7ijR@I7Ldv>XwkVv{`l$LHu0;8_7&>ki4ca%o^TR2JB%QJ>F4witR
l^F|Vae<`V`)BQQ{5>CV$eC%7B?&p8;J;cX16yMYgbK+EC~PK@^mK0or__ym)@R;f=QQuhU4JF_m2X3xFYKSK&KH!`|Ic)`-@H;hzhg|*m0X&(cABkGCU07|
B?PzX&-}SnjA;~?tZ=}UY5-n1_Wl8}>sZFn4|-7ORj%(;Vb~@6w{yT4OdQe&3j6+xB7vS+wH6Dmk#(y!s-|tmQ$+gOw6%9mB?4)f5!<%G%Y%3ShAIb&r5BrA
-&n~OT1cZw9729HX{j0jlTs!9(hoZg1EA>`k!3?))4?4mJWV0z9c<F4aO;USCu(qp_=G20B>_98YH~O!MBgd5twumU^uc&?z%#~@mUoFuKfo72f_Y;|M)f8B
<S$7@79U|`PN#}~t&T6|G?q0OI)gX{4IC?C1=SbMA#Vo7B><sB1iqAyt>{uXILA`}F4^Pcat>t@(Wyk83vt$}Y2Z`$CR`=|Z>q56?nTMIPsaQ6&9LPxAp9I_
WPT2Q!kqoy@wd{2pc&7HBvM<w`$%w^+p0;TTls!tIHv#4CO3XN?7J;;M4@GiZ9;#CZ6vmy+Xq5^Cc)aL5FBPiLwsI8FDemx;KS3~`CwdTT5)vSw2dSx3nc|N
w<V@EJ|ROJ{rRA09&?dTn(-J@o*M~8Ae`0!$9nW6+O%MNi+PD2^(AO9CvgE2EQ<Kd0fADllsIyZFHwRh{)V!(Bo%Z<%_rf`k|3Hb#!LyEl^Q)a-#b+7L6JVy
U8qQ9k8%Uoza;Gp-MO2brcIwATU_b8!2^`#uF}iWcJqSxK4uBqkUr!0szxLV@pHr(ynfl))jWJ%u3@=@#*$V_M4fq>upZFn5#K8qLkm?T_FwJfnS`krF)C4S
Ea1#rznn!E<T9w5R$YukOAOLqBy5YbBn6aHcEdLpmX|!~l^t62Q#yX@_Q{Jrj8U9I%ot-!2+?{Z1|<6&(i{;=;=`fUV=^FzSEiPww9HVd*&nvEIa}ptwGv4M
32Gz)*XkWX&rdx=Z}phQh$p6%p6nY7R$#B64xXC}5EjnqYbwJe{e<Xa(hPUL4xJw$<`W8lSIJ*nYvH(!FnjQ-5KE#<Y2szwBmr{FU4K)wVWz2Jwk1M`7bAEg
2E%I<S!LL3iYd5X&`ySBl_dVXzRKCYPf5+OJ8ZOa<0<`_H-q|j54{0np|dP5s-KxND%d0dyvzPc?;gLMC1oJdI^K}YF%%$3hQYAw$T_<c{nSZC9Xnnm|6GeY
<BlNr-KRhBrUJTGfe3hR8$Lh~o2Q&>ks;VteHM`bBVZLjrr3W`AaL*H@87kseBw|;)Mo2YR&h2`qh&lAb;I}?Bds4>CcH5IGC@*X_VU942)#83SDC|P-w_bd
P9vv%z3Li<BQW3!=-b<kIs_tA3ww3|T(<eD{8x%xVvGJ*Ekph8+CA}BBh~)D*OKG^rkJZ_hjPlon~x)@%Y8%qm(VF}m<}MaVHMkABN*9jzBV1}>-IeQNNcnC
VD_ajnkc>~*WU0QJR%Z)4eOoRBkH&*2WoxIOUbBL=k{~q$fGmX5KpDk)T@aGeKdv}2-HAtBMhLbA#5DG43X0hpbYo|)#=tv0`=syLD8j(v*>wYjWY;3BlS5f
(cnDi--p(-CHRjTF(!rrzQNYRd3QvEQ8c0>%-%mBBL->UtxVog_gwYePpeZiB%?m8nAx8ph)wxB;GO-j`VX{mBl?SmpDBs>Iv2K(^FGOYf{1sJ1kI)ECW{$!
tjjk!7#_v*BLhKrB26rvY7UCkTJZ=%C4@}(^=Ugs0o^_e?BC2)E6C~LBmF&cu25)7M#Ud;x|UPT{?sX^>hZ0R$Dr`-LZ2yIU!{nkBLSw}TZA*Sn3oo!=Zt`r
#LJN(x>;(WejcCcD*-x$3;dCzBmSDNSA3Cv*kfQz7|Ktzw(BHToui;E%&O96#x%WlDA4Q)BLLQHEBCtJw&ni?H8gx5Jwwh9eIg;{CSKwfL3%vLr$s{mBmYZd
Gv9%_-K3JOeY%qar{5u6HSS`ZIX?fSgn^NNY2}srB5bNpS<VY8fS=1#&9Z3Of*F%_CgT=}oR^{O;C@Om#I$!Jq`*~Aczf<zwVvd+<#W(G48~AH-LXUH-J`HM
4!L{-&K)8*35Cv^ZOcUt=+*;?{}1jRza45f3`m1p=t-egoDW$L+9J{HUq3jO2PrAIV_K6s#>}CJ#&F=}Uq05wX`6X9pgCe^A{*P&w|Z77aRKXGRsduLu)pZI
=eS)~>}Zr<Rz2i)pVxyT=)U8vOv?qB;a|@0vx=1q0I`>7@>!i<*<S}d8tKQ_JToE=7sDxV#{Kj%3#g0rNeOw}^K>qE9p_k9NbPjA6h#J7cOvvfFf66x)U^!I
JmBqpd+{c9gv4wYIE$eWT}@F)I}U?RA_pJlefoFB$T`i86jQXYQzea%Gz|os6jQ^>E{JFWI{4ip`W7`h+(pa*)icBQWWCm!KXr+=w6a-2aHJv(6+PCLEr22e
nR%%I{j1AJVQ&$as87`<qAAbuO5&|kr3)2w7FgAK3?lsnP97~K{I>2&U@n(h@ioh5){41O7mCuW5%B0C{ADh5A_37o=f&MF8K>L4aX)?@&0!RD7Qj9pd+$=A
l)lDLSq1kZ{(tsCVi$0-XyDQSa45wQS20M5!NE;&+40T6vA`7;&%Yu7>bzX@YlhU0gCmV50jtiz(w*2MP}xy2U&i5Ul*#nJnj-%`zVEU~-&LKiWh@(0_i$e{
<PvTgRen<X=z&GYBdG?dA$D3z6K5Qav|~r5+$-agw%5}()mJlv`8y#*-cO(Gjwd0W&^O1mj!^0<A_vzpgbeKOzhL>(FkYmATZLJGhX8U<Av>XDs8(T$reg;N
+Bzu!1(at?N-GKfzPf?@VT(NJzy%@CC`I;t1s1SebR*7V^H!RUjDClb8d`L%jL7~7H}cmPAsz*(LxF=2nPY0hT1PlEQV;a5!{IXlOW>G`uvQarvUnlqcuQiC
-F&~eCWFk$$QjzWG2jWSS15fXVACeRDhC&qArBgxvWmN58(sk^)L`RkR=b|KErkh|=jI`|Qb8rF>zg6-uv$;r;{PLQbl~o%3Jhk2XQQgLs2BBvk8BnZx;zZC
AqSVoY?vQXtxXDQ)l0N!cv~de_zJGe|D&>^&`t$2qH`hn(_+RmpY4-~>?w)DNzg=Ou9Bw~yA&r-^A1ZEI-=FFAp_83({|?AH@oc$O&{rs-k{>&_#7Py4*fDt
wKeFjo3bJN=ifZokj4E!c)c4`EtrZZ<dc{L97YB(i_=c-!U|JSApz<S<*{=z&{fxB-c?vQ-K9QoIog#Te|ZI5Y0!)elBps7b5f~!sxKW5F4`Lqa#8o7NaFIL
e*LCZtJI-UR3g>PAprHn8cyVf4uSqJumn*HKk!1FO}pZBpK_8INd_sYR7fHJIf5s4n$#9IZ%`c7kA9H&PO8KMB>}(c0y%V(-ZoY%AbTa)<Q>f;PkOy9pT;4D
^;<mxtp_zx-5!wE{&=NzG$5S8x{%5KQF~2vHkX+ONHjA0E5COpKWo@=38+1BV4om8r$v`or^pY?oVBPWLytl~{N8Y4(cDjXk!<e-vi2Py&TE!JQi%Cng||gk
zH*X!fGDDwza|W(n)}7`n+d5jARgA&(;VH{RbifTj*G{RYtAf$-mnILC?Y;-L@xPqt{~??dp$+ibB{-#T1+pLBlb^L3M-vzF&f73g55yqxv3xzX>-;j$s(kA
7qkjFGZ`x5)0VL-=olIgPUwdEFm4VY^QcaJ1hi5fNR`%`d#=O$7)%s;Ev41AKV}vEfg;CDAP2GPCv&**Ic$|9cMMD5<%ra*c9<$?%ELDVtW@^?ZXo&DlFy__
yMskn$K(v>ffbof=b+`c!R~rwHp?a@+N~f1)}E%qVLlFM+1UZ9j=c6!UPtcHzQf<14$@}|%ml3<{O~ifaSweOHA~d}1W*RyU7Y<Xn5CFxqtiI_(oiO_AOY#B
%8be50}eHV<f<Z$$Rw!=Sreyma0_!$_>>qJzaaj4Dt-P%v5rf=m!mYnKClvURd6=bY>wew2)USYb<!XJ^TnB2>aCYVP%F-3433Y$ncEad@uos<V8o;Gx~Cf;
|2|96H-29txZ8vDQ9=$jB*pi*AT7de(~ziZLP&vBA9*{;Ie<!rUv2XrVBVES4IMb+x-0Kx{79!!BjIxtAD`HPAngX1$)KX_Ps{lPtv1b?yj|?e&yH$RPFBej
A3Qp;tbC3u+Qak-o`~e+fw978O1Z#`A^ZOHMVE0IAJ9=lgbr}Y8otTxCX(N8p9)zId>>mu6cDFS;(uD^A06Y}jh1-uv=f1Q{5vmpO|_SJA2K67R_U+aGW-Om
ALwBLcFETwIai)1{qnz{tBVQnBrRwY=0fJ~paz$y9}dwyN_uUgos4C%9cm&7<U1Zqy&(*k4qz!Cvt?}BAM{V2yE=ocxq9WYj!^<L5`zWpRV@fpwq$>oYj`dc
9|u-Us}<?_IOl>Ma|mS|e6EC{SbkKEoB5Q2O*CbXANn}cvkAf@mWfJP6&r&0Y;BTrEx3dM1Q+92@@Gr99|NHQ-p*}N-}$eLI(fEuDA|7M7@TIwZqvzd-YU5`
AN?hzDjrqrZTQBx(HLo8O7bgeGKhaCs!11RtP%&j9|6ko`$~Y3q9tOY7CE>_{FfUwgDqQM2_WSL&gm<hAO4rixJKaG*irO9_dNYL3hoHch1Q@H=>~T5yx$nL
9{}QW<JGbe13?oFxr>biQ&e>_|A@R&i1WT{H~fwxAOB8|b6v11y_Rgjaqj@mRKp_t42)nS3wHvhG|h?V9&ecuWgB`~Dal^Sgln{l?L1g$W9Y`>O!eD#>FdHC
sIrybOj3(U!^oXrkH-@iQD`{jc`NwIb~C}}a7G?B?K}LkPyM{$!?YMOvHPWxpBLF^KMU$DJWi9;n;z8}eB{ojp5GV&<<Sm?U%SLFL{LlEfwmUO`U3_Z9vc6*
%C(k_ybTJ>D~)P%>^qr1H>*JLY@!+II{ca*>hckGhWb8Z==G5^$T+kvce1NsQC;|hf3b|^HHIDyK;!MkCV>^yY>V|}a|I&&4?q%1{2Ul=d<2N{O&;~GICja`
(nKBraT^!dh7GY67Nafc@g!Tjf@+8O9tM9y0o_7CUAWCKZ?w`+q8!S>a#XZXKDlgkAE{y<`ts^#S<|m}d<cOm7arWY;MT&`f;<mc1jVFuI<y`GE;%{E`e(cE
G72_#dH<8Q&A(!C<Rvq$PgOuzAs+pQ@KoWCPMRD$7|`)w5exi*_H29f0^5gf`O#wz9s!O7<DIbCMO_fA&rBlmqlEJA6Q)$OcA6;SgTN;q{>yvZ!zR;wzx?f_
V9_ewv$wKRUh-V3p`SEHH6|Va!bfeGWNHqdG?B<X?cCB(v$XC-pNzTU@EhYckskkPpu2mmuvKZEv^EiHk4hd@!~(68^iii;xhfL|9bT{x5McGPj-+gUP5pQ=
?>%>+Z2+D6`Iw&R!LuE<(Hn0Bu#0D~))#w{#P7PswTfX;7^Il`AW`sL9WE2)oc@SIEq3l-3CC@6s^`Q6_d4E;${TVA8*v@nZ~Xn@p+6H{w2g|Cf1Rdrj5*Ve
hZfkac|P*n9TsCFux7G5KEF3gW_trZ=C3z5>wra_+@ulwJ|`XSzU(u|yCiIkh-4#RkAlupp~RJ`xV+-*xt0-(9SYn6tzH?~+NGd#G$x-0u(O}7WE+)vsPxn6
X6POFq+H9B8b2vs>`DnoPu_tXnVaSK$HF$^ts~F79R)%|76xw+3%7%f9(g}HeGauF2-!1H`NYf(xo{o(^+OsHK-ty(kGnWQ-LpU<a6hFt=#XxP4%X0m9RiBh
NSDqzo2YsW;-h!Ky2@?o5v0+53njC56|)`w3~=6kzH;qtTYzOD#|gVNgcl0!5tM|A{MjfS9RWHQQ-UhQ5zaROjiwS4ET+b)uYq>8XlWFsYEK>i4?KvM!R&n@
`49(yPlrfMBwp+cu5`q~Y<Qw79RQb3xd!qWx}|0K9nf9y;q`PU<@Wu3%yX+z`bZp%D{s-C5SjYPnSmr1stYD!o?<Z*C_B_`I9Hn-NWpYZE6#zP*x+Nnh&CEb
VCv*$#*w?#mj<MY9LQiugjAj6^R!IwlHV;XAXFNmv;XA<8ovdO(;On}9UlLFylI4(fAKvszUCOWkbE2kPaozeGK(DLR-EP8lC!xf3c8^6J7$M;k^LmClZ^{#
XG#AY5V`cVboNwN<YNX@A>&&&TrX}lt(1=^d4pKu9P>WAm1F2lt;KBSz;ZHEu@~}uugNedZEV-XbQ}l&4818Zu$c|Fc6wpBGP34chze8FK;n7buv8rR==lBg
8Ec=sR?pR@jY1J^rP)C2y^Uo!5BGQ+1JI$f#xhMXT?^Awz^FAzpJ}ox$pR3JtJIC59Q_$0qDO%jFXth67JT37h(xv^ys{9^iBvy66&wN3__&~+^s7HLpvOS4
!hnoQHTA5xB8SckbJQIEp2OyCviNWe^XXG@s72D(HOh}j#qy0DC3|=r0Nmx;<25X^p(5qjmyd@~eY7ZxH}kP1t`tvU9RFBky0QR|fB5MyuF+|4iZP1pk&?zc
i(eqG9~)@4ndy4DX70lmP2<?y>w8#qDkuGi?%_O26&tXna05aCxxLdpyYuR}E4QA_{Lje2gubrV9UC!*o|fVh?x|>$Jg(-$yUwIMruGv4R6k!C$Q#;&ogRN-
ZToip$n@R7d4-M|6(+P7yyTJ;Z5tO}uYx<R`6l1BwC@A}Lq<~jcg1rE!m{+bI2-O&ICJ8i6O`u?6FbIPgyn@2tx+K`j%>)!3L6UmTR5Pn&{r5D8dhN<II8<H
{bh~UMHZhMog4SDb<m&kBF6fo=y~VQuGEp_Dsv0QP6g@vTpI-{k=!enH-L~r%iq|+XzY9Wo!v8^JUwjk!W;Y=knD}xTgp#HOpGq(!Wg!@oA%$Y6Fp-d^&0|f
hYLY2LW%=i!#FNaocpJ%Y}wy8?AS`>w;TQ~RNw^Y##uvIji6Q6t6z7|2FIaLQ8Hg~CK~}Ebph%<TUjav{}iZRv%*V9xHzx(r#`D_Y#aY3IC?m|8vt_Cn{-_P
;GfR1%i#)i?#ar3eH#FV;w$Trn6H_5B{3c&3U0yi`xP*nzya%QNE(`>BHjDvwgurumb_AEfn&;cR#l`yvQcqQ8a}S~a?G3;PJkJe(beoSSR@U~b{AbzbH3#o
(DNl~;HemtpR1Er7QM4E(&>rGR#k#>v{V`$449VdT2A7Pu^LJTBEmNXiG2j1dHt)}M;hulq2tBXSQwuQUpt^k%ygvd;J^*r)h(cq8Vzi4uAXR`MLN2M?x9#6
siDV#_E76TuJyAT_41@0nR-rFNmW~!Ju_?KvfLwyn^mmJEG!xZFH4R|k<lsWR;aNv^bWu{S2)-rc#(+(P#XJRy>^E9LOh&dvmtQIpw|6@I6FuJ>-)I58Uoiv
+J;}N+B&AcLe#c|&==-b>jIJV%IxwQ{otoDKRhlnI2~k`oaX|Ii3@kMlVf<;W%3#UO$MDxl_R%OVS)JI@mwhrJg1XJ4F2LFR~r8Zd=Gwz%hl7GbzWxfdR%JY
DDNdRi4xBy8UUC9<}sHWL&Tit9J9p-qCH(E%+QDxZfgM<j<Uq~LrP<*(S<b@0A|z5@#V>(p-n0>cNs+|aj=7J-lB>e-3d+627_=XYeGh#?-0is%!93x5R+<p
zj4Ew{8A;@EkI&ty=DkN?HM0hs`*uy;M;TIvW2?cooS8y()$EF{P`Fe=&u9JVq&w>YXU<Kn)(y^gLv_i$kbB#ju{Rrjl$~d;pB?WDLG@9IxngPPGKruo@?_N
^?E^l^^bw-LXQ}vcMBbrVdS1q@}kZL0vQHiqS4-4DsA$O!qnw(?p%1FIlqTcgWE0{`$V;Vrfe&T*l(WTluNp}=xE=(JoPxTVi^M5Mt}m*`-J`Ws!*WjC-F9g
JX@@|ab-3c{oz(gTkn%^CJGBC*e7B|>c@#@i?qZSq8R~4FwL@#e__rWF!4vgb3e<;1M~mH5?hrS{|(RFH<XecOI)k4N(2llYsg&Cmt(=Pvl#%9o_pI?vk7Ap
`cXr;s|r105RW>JIlU+tlvY%*ZgF%{Eu@|ZNMgJWvSd?9s?7Y=7(k2mL^p*Pf@p{RVVM#6iQ3fR00KZt$r#X8OWO1KwOP-%UP6~*PnV!i2@I3(Kg}2%ea*$F
Oowt7Cz!T?Ss!~LY^u^joaqi2>ig*GvbD*8c%`9V7thWv3T2mcw33p27z~B4vSvt|l!1;m?`@cv4rRrxe-tAy0~q$kD;iBXZ}v4)l9~C(SqqQlr|InRKQ|Z!
daJQ!J6pQB$QIVLtT)%Z1uLelggGx5`}f8z53MAtI7ALe2I^20p#YO}r5^`<7y@GN(Y|Q;9kpI7!hK66kVBb^%~<T-Vi^8D@O;N5FWZ>76ewOt|89JYcLo2~
NbDE^2-YvW**8v)W<qB|UY1jVkV5`ig~;z1|2>eI8$zcXnnd4WM2Dsd)VmTQcS}8S7jiy)9cZT=1`9Lj^xGM}dJYN)58xF%7pysb5SFU}vY(oQYJjv=UBF%J
W#_IQ7cmHshz|Np@Si*eWKxATjA69JSuU*$7u*&ZBd6e(p`4fXVW8#)3oNyLqS?M47ZmSwT#EKA6QI_!m^x2q<36gtkK@?47x1q=7t2RJG+i^(NpDHd4jo<A
?xH+^7YO6<f*0PTG$4G-hjrvPXLB0o?Ox{`7x{q!Uu1rMt5i*Z;4Yyz?%NU-DK)9D7X!f?WwY*nS%o6Q07MWp5`$DTRzqdc7yUw$wTBrR+5VxN5c*je^CFD6
xZAHO7Xg!n`Ci+#@6MkJn30c8)3<-uuYd^Q7yjAYWMbdR0JakNe|>B6ii%kN@B7of7XYYeV`D{cgvx8O7(G^B-5MbRl#VjP7KLO<{PG~#V$K*gsr-@!7C-D}
`G~3(McG5A^A7YcZvaYr?fKbUIUL0p6VMjTHGo1R_nJ7NN3rQXu&)qJ_<G767Zx1I(^eI;GQjhSWb)J&UGT%QsU+Mb7V8*6DdbRCP$I&BYr_X{yhKANnw(%3
3&?inWS4A-EF2|@WZhmqp63u6`5PAZbM3~$jNEWU_+^yv!qY*3=rn+$vlax(M!xFh(agtu6%EcYc#@QWVH$L?7W{{nC-yuNq5Z(zP(-kM^(kos^4&BR0q*d>
88j>M=LUFh4*-=r9f^W6(Tx`Vncla+=+LSHKe?^`OP0B)m@}1Y%@zR0MwS|ZuLxo=4b*JPD6fxmk^=E_7XNUy!mQMCW#FAHQR|2)qc?hZireiKPSB#TAs(Y5
g1iQ}mCLh@GZmRpS{26}{Z2HF3ADvZNt!_TF}V?-1!74R9}}CuLFe>T&s{|WP1nCaxVi5#$rb6D4Iat=vBjZjt(wqZ%cosyp@n!A3?_~yf8_y&8^1mn8>xax
8Y!=L_!aj+hf0)sb-;z%n_)1*!Jhh^9f95z1htNhH*N@`nI!X*(Jx2_Mw8oy*%kbqCI_v!43H6A4CXcz21eMDUzHdY0nYiv-ptzKr;qU~1sZdDzXTR$dKLb&
g|dq>e*89jC)4;IWh^Vb_Q<yt0I(Y!thk2S<vCoz(1qZ)6>pcdTNHt@r=9m+s^o=Js(lWyB|(47bL<pCQVlE6&GA;p_24|M`SqUILdla9(0-!Zx0nmvEwCJm
`>F-<op#FJ6d1Qrc{M6fDyKOf-LS-5Nw_Qi))ekhjrA7ws3jgkMT@)O3cHOUnp6}C99uvnKXVfOdfK>IRXnY9V4cbo`F)+rp0-1g_7|l%cIKi6=g$Cw6a!K2
Cmd5We(B_hZsU`Qoy^Lu8WjDZi3bb#{e|#68HIuHzwH$|vnmt;G6K{aE`*4}B|~Iv_PD}>-LNDS|0V5G`#@#w3#R?$DuGKtPwcb=6Ku*tHIQ!t3Q74*z8fI1
Er)Uq6S9(bMr9~fa69fL=ep6!ji-yr6DBF_OCP*mwcf{ThngUKPGS$N6Xf4>COxfM^>=NIp2>gW8??%^6Ad$aW7Z@>V%s1})@=vZBfz7=6ZW9vRKYc`)H2?;
g*(658OUs`69j+7t)}H?sa<yzPM>qDP^MSg6a3F&SEOfxveK$s7I!XBybO+Z69Iy50YaSPDw51L*RfHk&$fp76aMa8j)2KYL`c`UJvIdcH?R`w5`Tk`yBQ0j
hf>;+H34tXqgSsIrO_L-lzalt`<z9qbR_#$H-8c-S7Rga@To&b#f0|FZ<5&opc3NDBcQq{VkT~uJ?k-Ki$Tam5)CJLCmo51Y{e%zmX=AlI^duZ_P8fDxAF(k
X&dk{-mQ2bKl>5{8ba|Bmi`kjO*R?%6;}>(wG#as;qXRoWy`{1#?H1Tf0URp5&=M=-lf+oHge6wN3GZ*x4Hci{~k|Ctll*DfPDO5HlPC#imee}s~A9XS=q6%
0;0cbi%O(u5xl$yw#+6TOI(Ro<oMVJ@$L~D*~9aFr}G!~7~#6H5pLOu5$teJZ#9V^_MlUA&dPiF5gic+<ujTd6WS?VYxP(OCetQW5&Ct|t$oa>@ecG=q{swV
nxYW`EWl%N;)QZ#*|Ti%30#xQ5&n6(5XrbUlN7=?je)ilc?%H$l%(Hv!DuAl`Kip0jSS{+5SQedV>gW-Y7GO_8?~Bd4-h6=>j4N@PqDp+Cw7vx6FCs&C~z!U
Ist0aN&=Xb&eQl135bp)KCd5;D#R*rdG%=95cyRwlFqFSN4$h<1#3`2$`ArZ5`m;a(ygt!(+U?BL1hsBX(s9PP-=ur0KW5@A*-4Y0EC$Q*n9nti|a8DisRmN
52IUG<xi#XSO?q{iZ8Xe4;-;}7S);TJ=F6(Kc7-@59{?4>6x~T@6t9H5=z~;4+Y!WFJY7}wToi&sNCl=5Bum^^-dw5(Eg4Y`$v1&4*?#UN@nkoIqh<t+Mkv$
5C1pAZ9nL=SM)X0p!a8_4l=l+=?9qYF!r;<fcn`E+>3CJxejHM_^MY)si6)CGq1sZrlkh$<W-E|zYh9B_R+y(abKK0L`vyq4goN(EsJBS0ZY`%mou3T|0;|Z
BLz^bV-vEn)9ei<uLJmVIOV{V2p7AP4dmGtvtnsYJ@k5*$FU6rBdm4Dt17CRZ*{Bv4gD5Q<{Ht|o~`+#;!+G*@zoTiDW|(jlX`m$z<nyWSfXNnxb51i3<YR_
3x%PUdGq8}1PuHs@{ipTM|b9Ai;oK|diJPL)}aHu6$1<4LVuk8WthsOax%5T>P7"""
TA_B85="""Isa)U3Ln11Y(7ga)GxP3K8Jl$=gA$pRJh9E@W!engrlRS<i=s(DQS6NXO~UPsU5YNw<UWq3a&Us(4yp4)g9)qS|NLZhy8oOEBq;OM-EeX4i-t(>4g$1qQbo@
mHU>!KH&k(OO9fzw<5$)`6xy>5lMYHTN|&^vxY0o!AIBlT$K@uKR`kjL1jm)=qv$(IUVFC28Ubak`K=}h`GAnZjq=pQGA{;I0nncb>^t;_uT|uTvL%N@p|=E
;`9e9X8Ugusumy(?n25Go26X9p=1@!CU&16qy4|=m)x@Um^cH8m}yc@Oha(NyQKi7b%$WLMO()#jHLU)({Yf{b*jP$<R5Q&oWKpzTXLv#ADfg8MIh?j(KR>%
J=k;oW<bVFI1deu=BFMx;$=9jgxj^_QrAntI#P&d%V(M3N6TW{(cfMLtm7m7b$2M*oE7Xi0iB8q2=2P@UU@lCvs>J!8FX#zAZ%#Q&iep6=Z-;s&1W5VX7AP{
@n1^KdzWA@aJQXyX|c@~H~~U+`BeRh63V|Zi$g$~)^~-JH7>oZl@u@0Xs-WjwxY&QX2k_?z?#v-NfOEfM>?El%t{P?+Bg9R&pw(hWW(F_dlRbH9f5HH_Y|Zp
qy-WJqQcgWs&~JD#(UE|;6p690X=WF#Ph#&;V|*Zgg-a{-iPsgucaY>B{pW-`c`x+em<)U78d~zk%3QVF=qWt1TCJK&zShtSxuI{yY8BwB{X5%r{Lu{0Kcxz
VjJWrJ18JeF6K5@w`Y6w)-`vs(QI9v40k37pS71uIz~wvi~?&9F&fSak|(zZfD5seH~^=uJ@^@h@T{jh-S9F6*AwMsv@e?V1cO}5Ax7LvS=_`w%CAmnJhFX;
Q9AR`G?T6@7<MV?>No(DbwN~{I{v&K_ETMo*r~?$@Kk_jBc;J7#9`_|(Am!+owzWp83}8M7t!8!tlU<ysEm=cNyz"""

def dn(x):
  return np.nextafter(np.asarray(x, dtype=np.float64), -np.inf)
def up(x):
  return np.nextafter(np.asarray(x, dtype=np.float64), np.inf)
def dn_f(x):
  return float(math.nextafter(float(x), -math.inf))
def up_f(x):
  return float(math.nextafter(float(x), math.inf))
def iv_add(a, b): return (dn(a[0] + b[0]), up(a[1] + b[1]))
def iv_sub(a, b): return (dn(a[0] - b[1]), up(a[1] - b[0]))
def iv_mul(a, b):
  p1 = a[0] * b[0]; p2 = a[0] * b[1]; p3 = a[1] * b[0]; p4 = a[1] * b[1]
  return (dn(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))),
      up(np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))))
def iv_div(a, b):
  assert np.all((b[0] > 0) | (b[1] < 0)), "iv_div across zero"
  return iv_mul(a, (dn(1.0 / b[1]), up(1.0 / b[0])))
def iv_sqr(a):
  lo = np.where((a[0] <= 0) & (a[1] >= 0), 0.0, dn(np.minimum(a[0] * a[0], a[1] * a[1])))
  hi = up(np.maximum(a[0] * a[0], a[1] * a[1]))
  return (lo, hi)
def iv_abs(a):
  lo = np.where((a[0] <= 0) & (a[1] >= 0), 0.0, np.minimum(np.abs(a[0]), np.abs(a[1])))
  hi = np.maximum(np.abs(a[0]), np.abs(a[1]))
  return (lo, hi)
def mp_iv_to_f64(x_iv):
  lo_m = float(mp.mpf(x_iv.a))
  hi_m = float(mp.mpf(x_iv.b))
  while mp.iv.mpf(lo_m) > x_iv.a:
    lo_m = math.nextafter(lo_m, -math.inf)
  while mp.iv.mpf(hi_m) < x_iv.b:
    hi_m = math.nextafter(hi_m, math.inf)
  return (lo_m, hi_m)
def _c_iv(num, den):
  f = Fraction(num, den); v = float(f)
  return (dn_f(v) if Fraction(v) > f else v, up_f(v) if Fraction(v) < f else v)
def iv_sin_arr(a):
  """Libm-free rigorous float64 interval sin on [0, pi]."""
  x0 = np.asarray(a[0], dtype=np.float64)
  x1 = np.asarray(a[1], dtype=np.float64)
  def sin_pt(x):
    y_lo = np.where(x <= HALF_PI_IV[0], x, np.maximum(0.0, dn(PI_IV[0] - x)))
    y_hi = np.where(x <= HALF_PI_IV[0], x, np.maximum(0.0, up(PI_IV[1] - x)))
    z = (dn(y_lo * 0.25), up(y_hi * 0.25))
    z2 = iv_sqr(z)
    p = _c_iv(-1, 39916800)
    for num, den in ((1, 362880), (-1, 5040), (1, 120), (-1, 6)):
      p = iv_add(_c_iv(num, den), iv_mul(z2, p))
    s = iv_mul(z, iv_add((1.0, 1.0), iv_mul(z2, p)))
    s = (dn(s[0] - 1.1e-15), up(s[1] + 1.1e-15))
    q = _c_iv(-1, 3628800)
    for num, den in ((1, 40320), (-1, 720), (1, 24), (-1, 2)):
      q = iv_add(_c_iv(num, den), iv_mul(z2, q))
    c = iv_add((1.0, 1.0), iv_mul(z2, q))
    c = (dn(c[0] - 3.5e-14), up(c[1] + 3.5e-14))
    s2 = iv_mul((2.0, 2.0), iv_mul(s, c))
    c2 = iv_sub(iv_sqr(c), iv_sqr(s))
    s4 = iv_mul((2.0, 2.0), iv_mul(s2, c2))
    return (np.maximum(0.0, s4[0]), np.minimum(1.0, s4[1]))
  s0 = sin_pt(x0); s1 = sin_pt(x1)
  spans = (x0 <= HALF_PI_IV[1]) & (x1 >= HALF_PI_IV[0])
  return (np.minimum(s0[0], s1[0]), np.where(spans, 1.0, np.maximum(s0[1], s1[1])))
def iv_log_arr(a):
  """Libm-free rigorous float64 interval log on positive arrays."""
  def log_pt(x):
    m, e = np.frexp(x)
    adj = m < 0.7071067811865475
    m = np.where(adj, m * 2.0, m)
    e = np.where(adj, e - 1, e)
    t = iv_div(iv_sub((m, m), (1.0, 1.0)), iv_add((m, m), (1.0, 1.0)))
    t2 = iv_sqr(t)
    p = _c_iv(1, 15)
    for den in (13, 11, 9, 7, 5, 3):
      p = iv_add(_c_iv(1, den), iv_mul(t2, p))
    lnm = iv_mul((2.0, 2.0), iv_mul(t, iv_add((1.0, 1.0), iv_mul(t2, p))))
    lnm = (dn(lnm[0] - 2.0e-14), up(lnm[1] + 2.0e-14))
    ef = e.astype(np.float64)
    return iv_add(lnm, iv_mul((ef, ef), LN2_IV))
  l0 = log_pt(np.asarray(a[0], dtype=np.float64))
  l1 = log_pt(np.asarray(a[1], dtype=np.float64))
  return (l0[0], l1[1])
def load_certificate():
  mp.mp.dps = DPS_WORK
  mp.iv.dps = DPS_WORK
  S = 1 << B_WORK
  invS_iv = mp.iv.mpf(1) / mp.iv.mpf(S)
  invS_f = up_f(float(mp.mpf(invS_iv.b)))
  mus_iv = []
  s3_iv = mp.iv.sqrt(3)
  hpi_iv = mp.iv.pi / 2
  tol_m = mp.mpf(10) ** (-(DPS_WORK - 12))
  for k in range(1, R_MU + 1):
    m = mp.mpf(2 * k - 1 - 0.2 / k)
    for _ in range(45):
      arg = (mp.pi / 2) * m
      s, c = mp.sin(arg), mp.cos(arg)
      fv = s - mp.sqrt(3) * (m + 1) * c
      dfv = (mp.pi / 2) * c - mp.sqrt(3) * c + mp.sqrt(3) * (mp.pi / 2) * (m + 1) * s
      dm = fv / dfv
      m -= dm
      if abs(dm) < tol_m:
        break
    h = mp.mpf(10) ** (-(DPS_WORK - 14))
    ml, mh = m - h, m + h
    fl = mp.iv.sin(hpi_iv * ml) - s3_iv * (mp.iv.mpf(ml) + 1) * mp.iv.cos(hpi_iv * ml)
    fh = mp.iv.sin(hpi_iv * mh) - s3_iv * (mp.iv.mpf(mh) + 1) * mp.iv.cos(hpi_iv * mh)
    assert (fl.b < 0 and fh.a > 0) or (fl.a > 0 and fh.b < 0), f"IVT failed for mu_{k}"
    mus_iv.append(mp.iv.mpf([ml, mh]))
  g_raw = []
  cur_m = [0] * R_MU
  def rec_g(idx, cur_val, has_mu):
    if idx == R_MU:
      if has_mu:
        n = 0
        while float(mp.mpf(cur_val.mid)) + n <= A_MAX + 1e-9:
          g_raw.append((tuple(cur_m), n, cur_val + n))
          n += 1
      return
    m = 0
    while float(mp.mpf(cur_val.mid)) + m * float(mp.mpf(mus_iv[idx].mid)) <= A_MAX + 1e-9:
      cur_m[idx] = m
      rec_g(idx + 1, cur_val + m * mus_iv[idx], has_mu or (m > 0))
      m += 1
    cur_m[idx] = 0
  rec_g(0, mp.iv.mpf(0), False)
  g_raw.sort(key=lambda x: float(mp.mpf(x[2].mid)))
  assert len(g_raw) == K_GRANT
  raw = zlib.decompress(base64.b85decode(CERT_B85))
  pos = 0
  def get_int():
    nonlocal pos
    hdr = raw[pos]; pos += 1
    if hdr == 0:
      return 0
    neg = bool(hdr & 0x80)
    ln = hdr & 0x7F
    val = int.from_bytes(raw[pos:pos + ln], "big"); pos += ln
    return -val if neg else val
  Sc = 1 << B_CERT
  g_ms = [x[0] for x in g_raw]
  g_ns = [x[1] for x in g_raw]
  g_als = [x[2] for x in g_raw]
  g_c_frac = [Fraction(get_int(), Sc) for _ in range(K_GRANT)]
  p_dr_frac = []; p_c_frac = []; p_sh = []
  for _ in range(P_POLES):
    mant, exp2 = struct.unpack_from("<Ib", raw, pos); pos += 5
    dr_f = Fraction(mant, 1) * (Fraction(1, 1 << (-exp2)) if exp2 < 0 else Fraction(1 << exp2, 1))
    sh = max(0, -2 * exp2 - 38)
    cp_f = Fraction(get_int(), Sc << sh)
    p_dr_frac.append(dr_f); p_c_frac.append(cp_f); p_sh.append(sh)
  s_c_frac = [Fraction(0)] + [Fraction(get_int(), Sc) for _ in range(M_SIN - 1)]
  assert pos == len(raw), f"Trailing bytes: {pos} != {len(raw)}"
  slope_other = Fraction(-1, 6)
  for j in range(P_POLES):
    dr_f = p_dr_frac[j]
    slope_other += p_c_frac[j] * (1 + dr_f) / (dr_f * dr_f)
  for n in range(1, M_SIN):
    slope_other += (n + 1) * s_c_frac[n]
  s_c_frac[0] = -slope_other
  m_to_id = {tuple([0] * R_MU): 0}
  m_nodes = [(tuple([0] * R_MU), -1, -1)]
  def ensure_m(mt):
    if mt in m_to_id: return m_to_id[mt]
    for j in range(R_MU - 1, -1, -1):
      if mt[j] > 0:
        pid = ensure_m(mt[:j] + (mt[j] - 1,) + mt[j + 1:])
        nid = len(m_nodes)
        m_nodes.append((mt, pid, j))
        m_to_id[mt] = nid
        return nid
  g_groups = {}
  max_n_int = 0
  for k in range(K_GRANT):
    mid = ensure_m(g_ms[k])
    ni = g_ns[k]
    if ni > max_n_int: max_n_int = ni
    cf = g_c_frac[k]
    c_int_B = (cf.numerator << B_WORK) // cf.denominator
    assert cf.numerator << B_WORK == c_int_B * cf.denominator
    ac_iv = g_als[k] * (mp.iv.mpf(cf.numerator) / mp.iv.mpf(cf.denominator))
    ac_mid = int(mp.nint(mp.mpf(ac_iv.mid) * S))
    ac_val = mp.iv.mpf(ac_mid) * invS_iv
    ac_err = max(abs(ac_iv.a - ac_val).b, abs(ac_iv.b - ac_val).b)
    ac_rad = up_f(float(mp.mpf(ac_err)) * 1.001 + invS_f * 1e-10)
    cf_abs = up_f(abs(float(cf)))
    ac_abs = up_f(float(mp.mpf(abs(ac_iv).b)))
    g_groups.setdefault(mid, []).append((ni, c_int_B, ac_mid, ac_rad, cf_abs, ac_abs))
  pole_tuples = []
  p_dr2_f = np.empty(P_POLES, dtype=np.float64)
  p_r4_f = np.empty(P_POLES, dtype=np.float64)
  p_cpr_abs_a = np.empty(P_POLES, dtype=np.float64)
  p_d2_f = np.empty(P_POLES, dtype=np.float64)
  p_r_f = np.empty(P_POLES, dtype=np.float64)
  for j in range(P_POLES):
    dr = p_dr_frac[j]; r = 1 + dr; cp = p_c_frac[j]; sh = p_sh[j]
    fac = 1 << sh
    dr2 = dr * dr * fac; r4 = 4 * r * fac; cpr = cp * r * fac; d2 = dr * (2 + dr) * fac
    def exact_B(fr):
      num = fr.numerator * S
      q, rem = divmod(num, fr.denominator)
      assert rem == 0, f"Pole {j} not exact in B_WORK={B_WORK}"
      return q
    pole_tuples.append((exact_B(dr2), exact_B(r4), exact_B(cpr), exact_B(d2)))
    p_dr2_f[j] = dn_f(float(dr2))
    p_r4_f[j] = dn_f(float(r4))
    p_cpr_abs_a[j] = up_f(abs(float(cpr)))
    p_d2_f[j] = up_f(float(d2))
    p_r_f[j] = up_f(float(r * fac))
  s_a_B = []; s_na_B = []
  s_a_err = []; s_na_err = []
  s_a_abs = []; s_na_abs = []
  for n in range(M_SIN):
    fr = s_c_frac[n]
    num = fr.numerator * S
    q, rem = divmod(num, fr.denominator)
    if 2 * rem >= fr.denominator: q += 1
    s_a_B.append(q); s_a_err.append(0.0 if rem == 0 else invS_f)
    s_a_abs.append(up_f(abs(float(fr))))
    fr_n = (n + 1) * fr
    num_n = fr_n.numerator * S
    qn, remn = divmod(num_n, fr_n.denominator)
    if 2 * remn >= fr_n.denominator: qn += 1
    s_na_B.append(qn); s_na_err.append(0.0 if remn == 0 else invS_f)
    s_na_abs.append(up_f(abs(float(fr_n))))
  C_clen_u = 0.0; C_clen_u0 = 0.0
  C_clen_v = 0.0; C_clen_v0 = 0.0
  for k in range(1, M_SIN + 1):
    ub_u = 0.0; ub_v = 0.0
    for j in range(k + 1, M_SIN + 1):
      ub_u = up_f(ub_u + up_f((j - k) * s_a_abs[j - 1]))
      ub_v = up_f(ub_v + up_f((j - k) * s_na_abs[j - 1]))
    C_clen_u = up_f(C_clen_u + up_f(k * ub_u))
    C_clen_u0 = up_f(C_clen_u0 + up_f(k * up_f(s_a_err[k - 1] + invS_f)))
    C_clen_v = up_f(C_clen_v + up_f(k * ub_v))
    C_clen_v0 = up_f(C_clen_v0 + up_f(k * up_f(s_na_err[k - 1] + invS_f)))
  s_rev = list(zip(reversed(s_a_B), reversed(s_na_B)))
  return {
    "B": B_WORK, "S": S, "S2": S * S, "invS_iv": invS_iv, "invS_f": invS_f,
    "mus_iv": mus_iv, "m_nodes": m_nodes, "g_groups": g_groups, "max_n_int": max_n_int,
    "g_ms": g_ms, "g_ns": g_ns, "g_als": g_als, "g_c_frac": g_c_frac,
    "p_dr_frac": p_dr_frac, "p_c_frac": p_c_frac, "s_c_frac": s_c_frac,
    "pole_tuples": pole_tuples, "p_dr2_f": p_dr2_f, "p_r4_f": p_r4_f,
    "p_cpr_abs_a": p_cpr_abs_a, "p_d2_f": p_d2_f, "p_r_f": p_r_f,
    "s_rev": s_rev, "C_clen_u": C_clen_u, "C_clen_u0": C_clen_u0,
    "C_clen_v": C_clen_v, "C_clen_v0": C_clen_v0,
  }
def verify_crest_cap(t_min_iv, ctx):
  t_hi = mp.iv.mpf(t_min_iv.b)
  mus_iv = ctx["mus_iv"]
  pi_iv = mp.iv.pi
  A_cut = A_MAX
  exps_map = {}
  def gen_m(j, cur_m, cur_val):
    if j == R_MU:
      n = 0
      while float(mp.mpf(cur_val.a)) + n <= A_cut + 1e-9:
        exps_map[(tuple(cur_m), n)] = cur_val + n
        n += 1
      return
    m = 0
    while float(mp.mpf(cur_val.a)) + m * float(mp.mpf(mus_iv[j].a)) <= A_cut + 1e-9:
      cur_m[j] = m
      gen_m(j + 1, cur_m, cur_val + m * mus_iv[j])
      m += 1
    cur_m[j] = 0
  gen_m(0, [0] * R_MU, mp.iv.mpf(0))
  keys = sorted(exps_map.keys(), key=lambda kv: float(mp.mpf(exps_map[kv].mid)))
  key_to_idx = {k: i for i, k in enumerate(keys)}
  NE = len(keys)
  a_vals = [exps_map[k] for k in keys]
  A_iv = mp.iv.mpf(A_cut)
  D = int(A_cut)
  z_m = tuple([0] * R_MU)
  def t_pow_hi(exp_iv):
    return (t_hi ** exp_iv).b
  t_pows = [mp.iv.mpf(1)] + [t_pow_hi(a_vals[i]) for i in range(1, NE)]
  inv_tA = (mp.iv.mpf(1) / t_pow_hi(A_iv)).b
  mul_rows = []
  j_cut = [NE] * NE
  for i in range(NE):
    mi, ni = keys[i]
    row = []
    cut = NE
    for j in range(NE):
      mj, nj = keys[j]
      k = (tuple(mi[d] + mj[d] for d in range(R_MU)), ni + nj)
      if k in key_to_idx:
        row.append((j, key_to_idx[k]))
      else:
        if cut == NE:
          cut = j
        assert a_vals[i].a + a_vals[j].a > A_cut
    assert len(row) == cut, "Non-monotone key ordering"
    mul_rows.append(row)
    j_cut[i] = cut
  def ser_zero():
    return [mp.iv.mpf(0)] * NE, mp.iv.mpf(0)
  def ser_add(s1, s2, scale=1):
    c1, r1 = s1; c2, r2 = s2
    if scale == 1:
      return [c1[i] + c2[i] for i in range(NE)], (r1 + r2).b
    sc = mp.iv.mpf(scale)
    return [c1[i] + sc * c2[i] for i in range(NE)], (r1 + abs(sc).b * r2).b
  def ser_mul(s1, s2):
    c1, r1 = s1; c2, r2 = s2
    out = [mp.iv.mpf(0)] * NE
    w2 = [(abs(c2[j]).b * t_pows[j]).b for j in range(NE)]
    suf2 = [mp.iv.mpf(0)] * (NE + 1)
    acc = mp.iv.mpf(0)
    for j in range(NE - 1, -1, -1):
      acc = (acc + w2[j]).b
      suf2[j] = acc
    sup2 = (acc + r2 * t_pow_hi(A_iv)).b
    sup1 = (r1 * t_pow_hi(A_iv)).b
    ovf = mp.iv.mpf(0)
    for i in range(NE):
      ci = c1[i]
      if ci.a == 0 and ci.b == 0: continue
      w1_i = (abs(ci).b * t_pows[i]).b
      sup1 = (sup1 + w1_i).b
      for j, target in mul_rows[i]:
        cj = c2[j]
        if cj.a != 0 or cj.b != 0:
          out[target] += ci * cj
      if j_cut[i] < NE:
        ovf = (ovf + w1_i * suf2[j_cut[i]]).b
    rem = (ovf * inv_tA + sup1 * r2 + sup2 * r1).b
    return out, rem
  M_half = D // 2 + 2
  g_poly = [mp.iv.mpf(0)] * (D + 1)
  fact = 1
  for m in range(1, M_half + 1):
    fact *= (2 * m) * (2 * m + 1)
    deg = 2 * m
    term = ((-1) ** m) * (mp.iv.mpf(1) / (mp.iv.mpf(4) ** m * mp.iv.mpf(fact)))
    if deg <= D:
      g_poly[deg] = term
    else:
      g_rem = (abs(term).b * (t_hi ** (deg - A_cut))).b
      break
  g_err_abs = (g_rem * (t_hi ** A_cut)).b
  g_abs_hi = ((t_hi ** 2) / 24 + g_err_abs).b
  def pow_sinc_poly(alpha_iv, max_deg):
    K_bin = max_deg // 2 + 1
    res = [mp.iv.mpf(0)] * (max_deg + 1); res[0] = mp.iv.mpf(1)
    gpow = [mp.iv.mpf(0)] * (max_deg + 1); gpow[0] = mp.iv.mpf(1)
    gpow_rem = mp.iv.mpf(0); res_err = mp.iv.mpf(0)
    binom = mp.iv.mpf(1)
    for k in range(1, K_bin + 1):
      binom = binom * (alpha_iv - (k - 1)) / k
      ng = [mp.iv.mpf(0)] * (max_deg + 1); ng_err = mp.iv.mpf(0)
      for i in range(max_deg + 1):
        if gpow[i].a == 0 and gpow[i].b == 0: continue
        for j in range(2, D + 1, 2):
          if g_poly[j].a == 0 and g_poly[j].b == 0: continue
          if i + j <= max_deg: ng[i + j] += gpow[i] * g_poly[j]
          else: ng_err = (ng_err + abs(gpow[i] * g_poly[j]).b * (t_hi ** (i + j))).b
      gp_sup = (g_abs_hi ** (k - 1)).b
      gpow_rem = (ng_err + gp_sup * g_err_abs + gpow_rem * g_abs_hi + gpow_rem * g_err_abs).b
      gpow = ng
      for i in range(max_deg + 1): res[i] += binom * gpow[i]
      res_err = (res_err + abs(binom).b * gpow_rem).b
    q_tail = ((1 + abs(alpha_iv).b) * g_abs_hi).b
    assert float(mp.mpf(q_tail)) < 0.1
    res_err = (res_err + (q_tail ** (K_bin + 1)) / (1 - q_tail)).b
    return res, res_err
  def trig_shift_poly(A0_iv, B_iv, max_deg, is_sin):
    s0 = mp.iv.sin(A0_iv); c0 = mp.iv.cos(A0_iv)
    res = [mp.iv.mpf(0)] * (max_deg + 1)
    Bpow = mp.iv.mpf(1); fact_l = 1
    for m in range(max_deg + 1):
      if m > 0: Bpow = Bpow * B_iv; fact_l *= m
      r = m % 4
      if is_sin: c_tr = s0 if r == 0 else (-c0 if r == 1 else (-s0 if r == 2 else c0))
      else: c_tr = c0 if r == 0 else (s0 if r == 1 else (-c0 if r == 2 else -s0))
      res[m] = c_tr * Bpow / fact_l
    rem = (((abs(B_iv).b * t_hi) ** (max_deg + 1)) / (fact_l * (max_deg + 1))).b
    return res, rem
  th_ser = ser_zero(); tph_ser = ser_zero()
  th_ser[0][key_to_idx[(z_m, 1)]] -= mp.iv.mpf(1) / 6
  inv_tA = (mp.iv.mpf(1) / t_pow_hi(A_iv)).b
  for k in range(K_GRANT):
    mt = ctx["g_ms"][k]; ni = ctx["g_ns"][k]; cf = ctx["g_c_frac"][k]; alpha_iv = ctx["g_als"][k]
    c_iv = mp.iv.mpf(cf.numerator) / mp.iv.mpf(cf.denominator)
    max_d = int(math.floor(A_cut - float(mp.mpf(alpha_iv.a)) + 1e-9))
    t_al = t_pow_hi(alpha_iv)
    p1, e1 = pow_sinc_poly(alpha_iv, max_d)
    p2, e2 = trig_shift_poly(alpha_iv * pi_iv / 2, alpha_iv / 2, max_d, True)
    prod_err = mp.iv.mpf(0); p1_sup = e1; p2_sup = e2
    for i in range(max_d + 1):
      p1_sup = (p1_sup + abs(p1[i]).b * (t_hi ** i)).b
      p2_sup = (p2_sup + abs(p2[i]).b * (t_hi ** i)).b
    for i in range(max_d + 1):
      for j in range(max_d + 1):
        term = c_iv * p1[i] * p2[j]
        if i + j <= max_d: th_ser[0][key_to_idx[(mt, ni + i + j)]] += term
        else: prod_err = (prod_err + abs(term).b * (t_hi ** (i + j))).b
    th_ser = (th_ser[0], (th_ser[1] + (t_al * (prod_err + abs(c_iv).b * (p1_sup * e2 + p2_sup * e1))) * inv_tA).b)
    q1, qe1 = pow_sinc_poly(alpha_iv - 1, max_d)
    q2, qe2 = trig_shift_poly(alpha_iv * pi_iv / 2, (alpha_iv + 1) / 2, max_d, False)
    ac_iv = alpha_iv * c_iv
    qprod_err = mp.iv.mpf(0); q1_sup = qe1; q2_sup = qe2
    for i in range(max_d + 1):
      q1_sup = (q1_sup + abs(q1[i]).b * (t_hi ** i)).b
      q2_sup = (q2_sup + abs(q2[i]).b * (t_hi ** i)).b
    for i in range(max_d + 1):
      for j in range(max_d + 1):
        term = ac_iv * q1[i] * q2[j]
        if i + j <= max_d: tph_ser[0][key_to_idx[(mt, ni + i + j)]] += term
        else: qprod_err = (qprod_err + abs(term).b * (t_hi ** (i + j))).b
    tph_ser = (tph_ser[0], (tph_ser[1] + (t_al * (qprod_err + abs(ac_iv).b * (q1_sup * qe2 + q2_sup * qe1))) * inv_tA).b)
  sin_p, sin_e = trig_shift_poly(mp.iv.mpf(0), mp.iv.mpf(-1), D, True)
  cos_p, cos_e = trig_shift_poly(mp.iv.mpf(0), mp.iv.mpf(-1), D, False)
  fsth2_p = [mp.iv.mpf(0)] * (D + 1)
  for m in range(2, D + 1, 2): fsth2_p[m] = -2 * cos_p[m]
  fsth2_e = (2 * cos_e).b
  fsth2_hi = (t_hi ** 2).b
  M_pole = D // 2
  fpows = [[mp.iv.mpf(0)] * (D + 1) for _ in range(M_pole + 1)]
  fpows[0][0] = mp.iv.mpf(1)
  fpows_err = [mp.iv.mpf(0)] * (M_pole + 1)
  for m in range(1, M_pole + 1):
    err_m = mp.iv.mpf(0)
    for i in range(D + 1):
      if fpows[m - 1][i].a == 0 and fpows[m - 1][i].b == 0: continue
      for j in range(2, D + 1, 2):
        if i + j <= D: fpows[m][i + j] += fpows[m - 1][i] * fsth2_p[j]
        else: err_m = (err_m + abs(fpows[m - 1][i] * fsth2_p[j]).b * (t_hi ** (i + j))).b
    fpows_err[m] = (err_m + (fsth2_hi ** (m - 1)) * fsth2_e + fpows_err[m - 1] * (fsth2_hi + fsth2_e)).b
  sfp = [[mp.iv.mpf(0)] * (D + 1) for _ in range(M_pole + 1)]; sfp_err = [mp.iv.mpf(0)] * (M_pole + 1)
  tsfp = [[mp.iv.mpf(0)] * (D + 1) for _ in range(M_pole + 1)]; tsfp_err = [mp.iv.mpf(0)] * (M_pole + 1)
  for m in range(M_pole + 1):
    em = mp.iv.mpf(0); tem = mp.iv.mpf(0)
    for i in range(D + 1):
      if fpows[m][i].a == 0 and fpows[m][i].b == 0: continue
      for j in range(1, D + 1, 2):
        prod = fpows[m][i] * sin_p[j]
        if i + j <= D: sfp[m][i + j] += prod
        else: em = (em + abs(prod).b * (t_hi ** (i + j))).b
        if i + j + 1 <= D: tsfp[m][i + j + 1] += prod
        else: tem = (tem + abs(prod).b * (t_hi ** (i + j + 1))).b
    sfp_err[m] = (em + (fsth2_hi ** m) * sin_e + fpows_err[m] * (t_hi + sin_e)).b
    tsfp_err[m] = (tem + t_hi * ((fsth2_hi ** m) * sin_e + fpows_err[m] * (t_hi + sin_e))).b
  pole_th_poly = [mp.iv.mpf(0)] * (D + 1); pole_th_err = mp.iv.mpf(0)
  pole_tph_poly = [mp.iv.mpf(0)] * (D + 1); pole_tph_err = mp.iv.mpf(0)
  for j in range(P_POLES):
    dr_f = ctx["p_dr_frac"][j]; cp_f = ctx["p_c_frac"][j]
    dr_iv = mp.iv.mpf(dr_f.numerator) / mp.iv.mpf(dr_f.denominator)
    r_iv = 1 + dr_iv
    cp_iv = mp.iv.mpf(cp_f.numerator) / mp.iv.mpf(cp_f.denominator)
    inv_dr2 = 1 / (dr_iv * dr_iv); q_iv = r_iv * inv_dr2
    u_max = (q_iv.b * fsth2_hi).b
    assert float(mp.mpf(u_max)) < 0.25, f"t_min too close to pole {j}"
    cpr_inv2 = cp_iv * r_iv * inv_dr2; d2_inv2 = dr_iv * (2 + dr_iv) * inv_dr2
    qpow = mp.iv.mpf(1)
    for m in range(M_pole + 1):
      w_th = cpr_inv2 * qpow; w_ph = w_th * d2_inv2 * (m + 1)
      for deg in range(1, D + 1, 2): pole_th_poly[deg] += w_th * sfp[m][deg]
      for deg in range(2, D + 1, 2): pole_tph_poly[deg] += w_ph * tsfp[m][deg]
      pole_th_err = (pole_th_err + abs(w_th).b * sfp_err[m]).b
      pole_tph_err = (pole_tph_err + abs(w_ph).b * tsfp_err[m]).b
      qpow = -qpow * q_iv
    pole_th_err = (pole_th_err + abs(cpr_inv2).b * t_hi * (u_max ** (M_pole + 1)) / (1 - u_max)).b
    pole_tph_err = (pole_tph_err + abs(cpr_inv2 * d2_inv2).b * (t_hi ** 2) * (M_pole + 2) * (u_max ** (M_pole + 1)) / ((1 - u_max) ** 2)).b
  for deg in range(1, D + 1, 2): th_ser[0][key_to_idx[(z_m, deg)]] += pole_th_poly[deg]
  for deg in range(2, D + 1, 2): tph_ser[0][key_to_idx[(z_m, deg)]] += pole_tph_poly[deg]
  th_ser = (th_ser[0], (th_ser[1] + pole_th_err * inv_tA).b)
  tph_ser = (tph_ser[0], (tph_ser[1] + pole_tph_err * inv_tA).b)
  sin_th_err = mp.iv.mpf(0); sin_tph_err = mp.iv.mpf(0)
  a_ivs = [mp.iv.mpf(fr.numerator) / mp.iv.mpf(fr.denominator) for fr in ctx["s_c_frac"]]
  fact = 1
  for m in range(D // 2 + 1):
    deg = 2 * m + 1
    if m > 0: fact *= (2 * m) * (2 * m + 1)
    sgn = 1 if (m % 2 == 0) else -1
    if deg <= D:
      s_mom = mp.iv.mpf(0)
      for n_i, a_iv in enumerate(a_ivs): s_mom += a_iv * ((n_i + 1) ** deg)
      th_ser[0][key_to_idx[(z_m, deg)]] += sgn * s_mom / fact
    if deg + 1 <= D:
      s_mom2 = mp.iv.mpf(0)
      for n_i, a_iv in enumerate(a_ivs): s_mom2 += a_iv * ((n_i + 1) ** (deg + 1))
      tph_ser[0][key_to_idx[(z_m, deg + 1)]] += sgn * s_mom2 / fact
  deg_rem = D + 1 if (D % 2 == 0) else D + 2; fact_rem = math.factorial(deg_rem)
  deg_r2 = D if (D % 2 == 1) else D + 1; fact_r2 = math.factorial(deg_r2)
  for n_i, a_iv in enumerate(a_ivs):
    nv = n_i + 1
    sin_th_err = (sin_th_err + abs(a_iv).b * ((nv * t_hi) ** deg_rem) / fact_rem).b
    sin_tph_err = (sin_tph_err + abs(a_iv).b * nv * t_hi * ((nv * t_hi) ** deg_r2) / fact_r2).b
  th_ser = (th_ser[0], (th_ser[1] + sin_th_err * inv_tA).b)
  tph_ser = (tph_ser[0], (tph_ser[1] + sin_tph_err * inv_tA).b)
  t1_coeff = th_ser[0][key_to_idx[(z_m, 1)]]
  assert t1_coeff.a <= 0 <= t1_coeff.b, "Exact linear slope cancellation failed"
  K_trig = int(math.ceil(A_cut / float(mp.mpf(mus_iv[0].a)))) + 1
  d_sup = (th_ser[1] * t_pow_hi(A_iv)).b
  for i in range(1, NE): d_sup = (d_sup + abs(th_ser[0][i]).b * t_pow_hi(a_vals[i])).b
  sin_d = ser_zero(); cos_d = ser_zero(); cos_d[0][0] = mp.iv.mpf(1)
  dpow = ser_zero(); dpow[0][0] = mp.iv.mpf(1)
  fact = 1
  for m in range(1, K_trig + 1):
    dpow = ser_mul(dpow, th_ser); fact *= m; inv_f = mp.iv.mpf(1) / fact
    sgn = 1 if ((m // 2) % 2 == 0) else -1
    if m % 2 == 1: sin_d = ser_add(sin_d, dpow, sgn * inv_f)
    else: cos_d = ser_add(cos_d, dpow, sgn * inv_f)
  tail_tr = ((d_sup ** (K_trig + 1)) / math.factorial(K_trig + 1)).b
  sin_d = (sin_d[0], (sin_d[1] + tail_tr * inv_tA).b)
  cos_d = (cos_d[0], (cos_d[1] + tail_tr * inv_tA).b)
  S_ser = ser_add(ser_add(ser_zero(), cos_d, mp.iv.mpf("0.5")), sin_d, mp.iv.sqrt(3) / 2)
  J_c = [S_ser[0][i] / (a_vals[i] + 1) for i in range(NE)]
  J_r = (S_ser[1] / (A_cut + 1)).b
  J_ser = (J_c, J_r)
  SmJ = ser_add(S_ser, J_ser, -1)
  uJ_c = [2 * J_c[i] for i in range(NE)]; uJ_c[0] = mp.iv.mpf(0)
  assert (2 * J_c[0] - 1).a <= 0 <= (2 * J_c[0] - 1).b
  uJ = (uJ_c, (2 * J_r).b)
  uJ_sup = (uJ[1] * t_pow_hi(A_iv)).b
  for i in range(1, NE): uJ_sup = (uJ_sup + abs(uJ[0][i]).b * t_pow_hi(a_vals[i])).b
  assert float(mp.mpf(uJ_sup)) < 0.1
  inv_1pu = ser_zero(); inv_1pu[0][0] = mp.iv.mpf(1)
  upow = ser_zero(); upow[0][0] = mp.iv.mpf(1)
  for m in range(1, K_trig + 1):
    upow = ser_mul(upow, uJ)
    inv_1pu = ser_add(inv_1pu, upow, (-1) ** m)
  inv_1pu = (inv_1pu[0], (inv_1pu[1] + ((uJ_sup ** (K_trig + 1)) / (1 - uJ_sup)) * inv_tA).b)
  ratio_ser = ser_mul(ser_add(ser_zero(), SmJ, 2), inv_1pu)
  A_b = [Fraction(0)] * (D + 5); B_fr = []
  for m in range(D + 5):
    A_b[m] = Fraction(1, m + 1)
    for j in range(m, 0, -1): A_b[j - 1] = j * (A_b[j - 1] - A_b[j])
    B_fr.append(A_b[0])
  omtc_ser = ser_zero()
  for m in range(1, D // 2 + 1):
    deg = 2 * m
    bf = abs(B_fr[deg]) / math.factorial(deg)
    omtc_ser[0][key_to_idx[(z_m, deg)]] = mp.iv.mpf(bf.numerator) / mp.iv.mpf(bf.denominator)
  q_om = (t_hi / (2 * mp.iv.pi.a)).b
  omtc_ser = (omtc_ser[0], (3 * (q_om ** (2 * (D // 2 + 1))) / (1 - q_om * q_om) * inv_tA).b)
  trho_ser = ser_add(ser_add(ser_zero(), ser_add(ratio_ser, omtc_ser), mp.iv.mpf(1) / 3), tph_ser, -1)
  assert trho_ser[0][0].a == 0 and trho_ser[0][0].b == 0
  delta_crest = mp.iv.mpf(0)
  c_ge1 = mp.iv.mpf("0.562"); c_lt1 = mp.iv.mpf("3.0")
  for i in range(1, NE):
    mag = abs(trho_ser[0][i]).b
    if mag == 0: continue
    w_k = c_ge1 if float(mp.mpf(a_vals[i].a)) >= 1.0 else c_lt1
    delta_crest = (delta_crest + w_k * mag * t_pow_hi(a_vals[i])).b
  delta_crest = (delta_crest + c_ge1 * trho_ser[1] * t_pow_hi(A_iv)).b
  J_at_tmin = mp.iv.mpf(0)
  for i in range(NE):
    if J_c[i].a == 0 and J_c[i].b == 0: continue
    J_at_tmin += J_c[i] * (mp.iv.mpf(1) if i == 0 else (t_min_iv ** a_vals[i]))
  j_rem_abs = (J_r * t_pow_hi(A_iv)).b
  I_tmin_iv = t_min_iv * (J_at_tmin + mp.iv.mpf([-j_rem_abs, j_rem_abs]))
  lnJ_ser = ser_zero(); lnJ_ser[0][0] = -mp.iv.log(2)
  upow = ser_zero(); upow[0][0] = mp.iv.mpf(1)
  for m in range(1, K_trig + 1):
    upow = ser_mul(upow, uJ)
    lnJ_ser = ser_add(lnJ_ser, upow, mp.iv.mpf(1 if m % 2 == 1 else -1) / m)
  lnJ_ser = (lnJ_ser[0], (lnJ_ser[1] + ((uJ_sup ** (K_trig + 1)) / ((K_trig + 1) * (1 - uJ_sup))) * inv_tA).b)
  int_lnJ_crest = mp.iv.mpf(0)
  for i in range(NE):
    if lnJ_ser[0][i].a == 0 and lnJ_ser[0][i].b == 0: continue
    int_lnJ_crest += lnJ_ser[0][i] * (t_min_iv ** (a_vals[i] + 1)) / (a_vals[i] + 1)
  ln_rem_abs = (lnJ_ser[1] * t_pow_hi(A_iv + 1) / (A_cut + 1)).b
  int_lnJ_crest += mp.iv.mpf([-ln_rem_abs, ln_rem_abs])
  th_crest_iv = pi_iv / 6 + mp.iv.mpf([-d_sup, d_sup])
  th_c_lo, th_c_hi = mp_iv_to_f64(th_crest_iv)
  return {
    "delta_crest": delta_crest, "I_tmin_iv": I_tmin_iv, "int_lnJ_crest": int_lnJ_crest,
    "th_crest_lo": th_c_lo, "th_crest_hi": th_c_hi,
    "c_I_crest": mp_iv_to_f64(mp.iv.mpf("0.5") * (1 - uJ_sup))[0],
    "trho_c": trho_ser[0], "trho_r": trho_ser[1],
    "J_c": J_c, "J_r": J_r,
    "th_c": th_ser[0], "th_r": th_ser[1],
    "a_vals": a_vals, "NE": NE, "A_iv": A_iv,
    "keys": keys, "key_to_idx": key_to_idx,
  }
def precompute_cheb_table(n, ctx):
  B = ctx["B"]; S = ctx["S"]; invS_iv = ctx["invS_iv"]
  step = mp.iv.pi / (2 * n)
  cos_iv = [mp.iv.cos(m * step) for m in range(n + 1)]
  cos_B = []; cos_rad = 0.0
  for c in cos_iv:
    m, r = iv_to_int_ball(c, S, invS_iv)
    cos_B.append(m)
    if r > cos_rad: cos_rad = r
  u_iv = [cos_iv[2 * j + 1] if (2 * j + 1) <= n else -cos_iv[2 * n - (2 * j + 1)] for j in range(n)]
  half = n // 2
  def get_cos_B(m):
    m = m % (4 * n)
    if m <= n: return cos_B[m]
    if m <= 2 * n: return -cos_B[2 * n - m]
    if m <= 3 * n: return -cos_B[m - 2 * n]
    return cos_B[4 * n - m]
  C_half = [[get_cos_B(k * (2 * j + 1)) for j in range(half)] for k in range(n + 1)]
  return {"n": n, "half": half, "u_iv": u_iv, "C_half": C_half, "cos_rad": cos_rad}
def dct_cheb_iv(f_ivs, tab, ctx):
  n = tab["n"]; half = tab["half"]; C_half = tab["C_half"]; cos_rad = tab["cos_rad"]
  S = ctx["S"]; invS_iv = ctx["invS_iv"]; invS_f = ctx["invS_f"]
  f_B = []; f_rad = 0.0; f_abs_sum = 0.0
  for f in f_ivs:
    m, r = iv_to_int_ball(f, S, invS_iv)
    f_B.append(m)
    if r > f_rad: f_rad = r
    f_abs_sum = up_f(f_abs_sum + up_f(float(mp.mpf(abs(f).b))))
  fe = [f_B[j] + f_B[n - 1 - j] for j in range(half)]
  fo = [f_B[j] - f_B[n - 1 - j] for j in range(half)]
  mid_odd = (n % 2 == 1)
  f_mid = f_B[half] if mid_odd else 0
  c_rad = up_f(up_f(2.0 / n) * up_f(up_f(n * f_rad) + up_f(f_abs_sum * cos_rad) + up_f(n * invS_f)) + invS_f)
  out_iv = []
  nS = n * S
  for k in range(n):
    row = C_half[k]; acc = 0
    if k % 2 == 0:
      for j in range(half): acc += fe[j] * row[j]
      if mid_odd: acc += f_mid * (S if (k % 4 == 0) else -S)
    else:
      for j in range(half): acc += fo[j] * row[j]
    out_iv.append(int_ball_to_iv((2 * acc) // nS, c_rad, invS_iv))
  return out_iv
def eval_cheb_poly_at_nodes(G_ivs, tab, ctx):
  n = tab["n"]; half = tab["half"]; C_half = tab["C_half"]; cos_rad = tab["cos_rad"]
  B = ctx["B"]; S = ctx["S"]; invS_iv = ctx["invS_iv"]; invS_f = ctx["invS_f"]
  g_B = []; g_rad_sum = 0.0; g_abs_sum = 0.0
  for k, g in enumerate(G_ivs):
    gg = g / 2 if k == 0 else g
    m, r = iv_to_int_ball(gg, S, invS_iv)
    g_B.append(m)
    g_rad_sum = up_f(g_rad_sum + r)
    if k > 0: g_abs_sum = up_f(g_abs_sum + up_f(float(mp.mpf(abs(gg).b))))
  val_rad = up_f(g_rad_sum + up_f(g_abs_sum * cos_rad) + up_f((n + 2) * invS_f))
  out = [None] * n
  for j in range(half):
    even_s = g_B[0] * S; odd_s = 0
    for k in range(2, n + 1, 2): even_s += g_B[k] * C_half[k][j]
    for k in range(1, n + 1, 2): odd_s += g_B[k] * C_half[k][j]
    out[j] = int_ball_to_iv((even_s + odd_s) >> B, val_rad, invS_iv)
    out[n - 1 - j] = int_ball_to_iv((even_s - odd_s) >> B, val_rad, invS_iv)
  if n % 2 == 1:
    s_mid = g_B[0]
    for k in range(2, n + 1, 2): s_mid += g_B[k] if (k % 4 == 0) else -g_B[k]
    out[half] = int_ball_to_iv(s_mid, val_rad, invS_iv)
  return out
def _iv_cosh(x):
  e = mp.iv.exp(x)
  return (e + 1 / e) / 2
def _iv_sinh(x):
  e = mp.iv.exp(x)
  return (e - 1 / e) / 2
def bound_theta_phi_on_ellipse_iv(xa, xb, rho, ctx):
  """100% outward-rounded mpmath.iv triangle & Law-of-Cosines bounds M_theta, M_Phi on E_rho."""
  old_dps = mp.iv.dps
  mp.iv.dps = 30
  try:
    xa_i = mp.iv.mpf(xa); xb_i = mp.iv.mpf(xb); r_i = mp.iv.mpf(rho)
    xc = (xa_i + xb_i) / 2; hx = (xb_i - xa_i) / 2
    a_r = (r_i + 1 / r_i) / 2; b_r = (r_i - 1 / r_i) / 2
    xmin = (xc - a_r * hx).a; xmax = (xc + a_r * hx).b
    vmax = (b_r * hx).b
    assert vmax < mp.iv.mpf("1.52"), f"Ellipse hits strip: vmax={float(mp.mpf(vmax))}"
    u_abs_min = xmin if xmin > 0 else (mp.iv.mpf(0) if xmax >= 0 else (-xmax).a)
    u_abs_max = max(abs(xmin).b, abs(xmax).b)
    cos_v = mp.iv.cos(vmax).a
    assert cos_v > 0
    sh_min = _iv_sinh(u_abs_min).a
    cosh_lo = mp.iv.sqrt(sh_min * sh_min + cos_v * cos_v).a
    cosh_hi = _iv_cosh(u_abs_max).b
    S_max = (2 / cosh_lo).b
    S_min = (2 / cosh_hi).a
    Vt = (vmax * S_max).b
    if xmin >= 0:
      t_re_max = (4 * mp.iv.atan2(mp.iv.exp(-xmin), 1)).b
    else:
      t_re_max = (2 * mp.iv.pi).b
    t_max = mp.iv.sqrt(t_re_max * t_re_max + Vt * Vt).b
    M_th = (mp.iv.pi / 6 + t_max / 6).b
    M_ph = mp.iv.mpf(0)
    for k in range(K_GRANT):
      cf = ctx["g_c_frac"][k]
      if cf == 0: continue
      ca = abs(mp.iv.mpf(cf.numerator) / mp.iv.mpf(cf.denominator)).b
      al_iv = mp.iv.mpf([mp.mpf(ctx["g_als"][k].a), mp.mpf(ctx["g_als"][k].b)])
      p_th = (S_max ** al_iv).b
      M_th = (M_th + ca * p_th * _iv_cosh(al_iv * Vt / 2).b).b
      if al_iv.a >= 1:
        p_ph = (S_max ** (al_iv - 1)).b
      else:
        p_ph = (S_min ** (al_iv - 1)).b
      M_ph = (M_ph + ca * al_iv.b * p_ph * _iv_cosh((al_iv + 1) * Vt / 2).b).b
    sin_t_max = (S_max * _iv_cosh(Vt / 2)).b
    for j in range(P_POLES):
      dr_f = ctx["p_dr_frac"][j]; cp_f = ctx["p_c_frac"][j]
      if cp_f == 0: continue
      dr_i = mp.iv.mpf(dr_f.numerator) / mp.iv.mpf(dr_f.denominator)
      r_j = 1 + dr_i
      cpr = abs(mp.iv.mpf(cp_f.numerator) / mp.iv.mpf(cp_f.denominator) * r_j).b
      d2 = (dr_i * (2 + dr_i)).b
      den_lo = (cos_v * (dr_i * dr_i + r_j * S_min * S_min)).a
      tb = (cpr * sin_t_max / den_lo).b
      M_th = (M_th + tb).b
      M_ph = (M_ph + tb * d2 / den_lo).b
    for n_i, fr in enumerate(ctx["s_c_frac"]):
      if fr == 0: continue
      ca = abs(mp.iv.mpf(fr.numerator) / mp.iv.mpf(fr.denominator)).b
      nv = n_i + 1
      ch = _iv_cosh(nv * Vt).b
      M_th = (M_th + ca * ch).b
      M_ph = (M_ph + ca * nv * ch).b
    res_th = mp.mpf(M_th); res_ph = mp.mpf(M_ph)
  finally:
    mp.iv.dps = old_dps
  return mp.iv.mpf(res_th).b, mp.iv.mpf(res_ph).b
def verify_contraction_direct(info):
  global PI_IV, HALF_PI_IV, TWO_PI_IV, SQRT2_IV, SQRT3_IV, SQRT3_HALF_IV, LN2_IV
  PI_IV = mp_iv_to_f64(mp.iv.pi)
  HALF_PI_IV = mp_iv_to_f64(mp.iv.pi / 2)
  TWO_PI_IV = mp_iv_to_f64(2 * mp.iv.pi)
  SQRT2_IV = mp_iv_to_f64(mp.iv.sqrt(2))
  SQRT3_IV = mp_iv_to_f64(mp.iv.sqrt(3))
  SQRT3_HALF_IV = mp_iv_to_f64(mp.iv.sqrt(3) / 2)
  LN2_IV = mp_iv_to_f64(mp.iv.log(2))
  c_I = info["c_I"]
  a_fine = info["bin_a"]; b_fine = info["bin_b"]
  def coarse_bounds(u_edges):
    Nu = len(u_edges) - 1
    I_lo = np.empty(Nu); I_hi = np.empty(Nu); w_lo = np.empty(Nu); w_hi = np.empty(Nu); c_hi = np.empty(Nu)
    for j in range(1, Nu):
      ua, ub = u_edges[j], u_edges[j + 1]
      mask = (b_fine > ua) & (a_fine < ub)
      assert np.any(mask)
      Il = float(np.min(info["bin_Ia_lo"][mask]))
      Ih = float(np.max(info["bin_Ib_hi"][mask]))
      sl = max(0.0, float(np.min(info["bin_sin_lo"][mask])))
      sh = float(np.max(info["bin_sin_hi"][mask]))
      ch = min(1.0, float(np.max(info["bin_cos_hi"][mask])))
      if ub > PI_IV[0]:
        Ih = max(Ih, mp_iv_to_f64(info["I_pi_iv"])[1])
        sl = 0.0; ch = 1.0
      I_lo[j], I_hi[j] = Il, Ih
      w_lo[j] = float(dn(sl / up(Ih * Ih)))
      w_hi[j] = float(up(sh / dn(Il * Il)))
      c_hi[j] = ch
    return I_lo, I_hi, w_lo, w_hi, c_hi
  s0 = 0.005; U = 0.12
  s_c = iv_sin_arr((np.float64(info["th_crest_lo"]), np.float64(info["th_crest_hi"])))
  t_over_I_c = iv_div((1.0, 1.0), s_c)
  eps1 = float(iv_abs(iv_sub(t_over_I_c, (2.0, 2.0)))[1])
  w_t2_c = iv_div(s_c, iv_sqr(s_c))
  eps2 = float(iv_abs(iv_sub(w_t2_c, (2.0, 2.0)))[1])
  cos_max_U = mp_iv_to_f64(mp.iv.cos(mp.iv.mpf(max(0.0, info["th_crest_lo"]))))[1]
  mask_U = a_fine < U
  t_o_I_lo = dn(a_fine[mask_U] / info["bin_Ib_hi"][mask_U])
  t_o_I_hi = up(b_fine[mask_U] / info["bin_Ia_lo"][mask_U])
  eps1 = max(eps1, float(np.max(np.maximum(np.abs(dn(t_o_I_lo - 2.0)), np.abs(up(t_o_I_hi - 2.0))))))
  wt2_lo = dn(dn(a_fine[mask_U] * a_fine[mask_U]) * np.maximum(0.0, info["bin_sin_lo"][mask_U]) / up(info["bin_Ib_hi"][mask_U] * info["bin_Ib_hi"][mask_U]))
  wt2_hi = up(up(b_fine[mask_U] * b_fine[mask_U]) * info["bin_sin_hi"][mask_U] / dn(info["bin_Ia_lo"][mask_U] * info["bin_Ia_lo"][mask_U]))
  eps2 = max(eps2, float(np.max(np.maximum(np.abs(dn(wt2_lo - 2.0)), np.abs(up(wt2_hi - 2.0))))))
  cos_max_U = max(cos_max_U, float(np.max(info["bin_cos_hi"][mask_U])))
  ln_1ps2 = mp_iv_to_f64(mp.iv.log(1 + mp.iv.sqrt(2)))
  L_flat_hi = iv_div(iv_mul((4.0, 4.0), ln_1ps2), iv_mul(SQRT3_IV, PI_IV))[1]
  flat_part = iv_mul((L_flat_hi, L_flat_hi), iv_div((cos_max_U, cos_max_U), SQRT3_HALF_IV))[1]
  three_pi = iv_mul((3.0, 3.0), PI_IV)
  cos_over_3pi = iv_div((cos_max_U, cos_max_U), three_pi)[1]
  term_a = float(up(cos_over_3pi * up(0.68 * up(s0 * U))))
  pi2_half = iv_mul(iv_sqr(PI_IV), (0.5, 0.5))
  term_b = float(iv_mul((cos_over_3pi, cos_over_3pi), iv_mul((up(eps1 + eps2), up(eps1 + eps2)), pi2_half))[1])
  r_iv = iv_div((s0, s0), (U, U))
  r_fac = float(iv_div(r_iv, iv_sub((1.0, 1.0), iv_sqr(r_iv)))[1])
  c_I_iv = (c_I, c_I)
  c_coeff = float(iv_add((2.0, 2.0), iv_div((info["sin_max"], info["sin_max"]), iv_sqr(c_I_iv)))[1])
  term_c = float(up(cos_over_3pi * up(c_coeff * r_fac)))
  tail_r1 = float(iv_div(iv_mul((2.0, 2.0), (r_fac, r_fac)), iv_mul(three_pi, c_I_iv))[1])
  q_reg1 = float(up(up(up(flat_part + term_a) + up(term_b + term_c)) + tail_r1))
  u_edges = np.concatenate(([0.0], np.geomspace(1e-4, 0.85, 500, endpoint=False), np.linspace(0.85, PI_IV[1], 220)))
  u_edges[-1] = PI_IV[1]
  s_edges = np.concatenate((np.geomspace(s0, 0.85, 340, endpoint=False), np.linspace(0.85, PI_IV[1], 200)))
  s_edges[-1] = PI_IV[1]
  Nu = len(u_edges) - 1; Ns = len(s_edges) - 1
  I_lo, I_hi, w_lo, w_hi, c_hi = coarse_bounds(u_edges)
  def K_iv_pt(s_arr, t_arr):
    sp_arg = iv_mul((0.5, 0.5), iv_add((s_arr, s_arr), (t_arr, t_arr)))
    sm_arg = iv_mul((0.5, 0.5), iv_abs(iv_sub((s_arr, s_arr), (t_arr, t_arr))))
    at_pi = (t_arr >= PI_IV[0]) | (s_arr >= PI_IV[0])
    sp_s = (np.where(at_pi, 1.0, sp_arg[0]), np.where(at_pi, 1.0, np.minimum(sp_arg[1], PI_IV[0])))
    sm_s = (np.where(at_pi, 0.5, np.maximum(sm_arg[0], 1e-15)), np.where(at_pi, 0.5, np.maximum(sm_arg[1], 1e-15)))
    sin_p = iv_sin_arr(sp_s); sin_m = iv_sin_arr(sm_s)
    sin_p = (np.maximum(sin_p[0], 1e-300), np.maximum(sin_p[1], 1e-300))
    sin_m = (np.maximum(sin_m[0], 1e-300), np.maximum(sin_m[1], 1e-300))
    val = iv_log_arr(iv_div(sin_p, sin_m))
    return (np.where(at_pi, 0.0, np.maximum(0.0, val[0])), np.where(at_pi, 0.0, np.maximum(0.0, val[1])))
  def F_log_iv(s_arr, t_arr):
    p = iv_add((s_arr, s_arr), (t_arr, t_arr))
    diff = iv_sub((s_arr, s_arr), (t_arr, t_arr))
    m = iv_abs(diff)
    mz = m[0] <= 0.0
    ms = (np.where(mz, 1.0, m[0]), np.where(mz, 1.0, m[1]))
    t1 = iv_mul(p, iv_log_arr(p))
    t2r = iv_mul(diff, iv_log_arr(ms))
    return iv_add(t1, (np.where(mz, 0.0, t2r[0]), np.where(mz, 0.0, t2r[1])))
  a = u_edges[1:-1]; b = u_edges[2:]
  m_hi = up(0.5 * up(a + b)); m_lo = dn(0.5 * dn(a + b))
  du_iv = iv_sub((b, b), (a, a))
  du_iv = (du_iv[0].copy(), du_iv[1].copy())
  du_iv[0][-1] = dn(PI_IV[0] - a[-1])
  sa_all = s_edges[:-1][:, None]; sb_all = s_edges[1:][:, None]
  a_row = a[None, :]; b_row = b[None, :]; m_hi_row = m_hi[None, :]; m_lo_row = m_lo[None, :]
  du_lo = du_iv[0][None, :]; du_hi = du_iv[1][None, :]
  far_right = a_row > sb_all + 1e-12
  far_left = b_row < sa_all - 1e-12
  sa_r = np.where(far_right, sa_all, 0.1); sb_r = np.where(far_right, sb_all, 0.1)
  a_r = np.where(far_right, a_row, 1.0); b_r = np.where(far_right, b_row, 1.1); m_r = np.where(far_right, m_hi_row, 1.05)
  sa_l = np.where(far_left, sa_all, 1.0); sb_l = np.where(far_left, sb_all, 1.0)
  a_l = np.where(far_left, a_row, 0.1); b_l = np.where(far_left, b_row, 0.2); m_l = np.where(far_left, m_lo_row, 0.15)
  Q_lo_r = dn(du_lo * K_iv_pt(sa_r, m_r)[0])
  Q_hi_r = np.minimum(up(0.5 * up(du_hi * up(K_iv_pt(sb_r, a_r)[1] + K_iv_pt(sb_r, b_r)[1]))),
            iv_sub(F_log_iv(sb_r, b_r), F_log_iv(sb_r, a_r))[1])
  Q_lo_l = dn(du_lo * K_iv_pt(sb_l, m_l)[0])
  Q_hi_l = np.minimum(up(0.5 * up(du_hi * up(K_iv_pt(sa_l, a_l)[1] + K_iv_pt(sa_l, b_l)[1]))),
            iv_sub(F_log_iv(sa_l, b_l), F_log_iv(sa_l, a_l))[1])
  S_cap_hi = np.maximum(np.minimum(up(sb_all + b_row), up(TWO_PI_IV[1] - dn(sa_all + a_row))), 1e-15)
  Q_hi_d = up(du_hi * up(iv_log_arr((S_cap_hi, S_cap_hi))[1] + up(1.0 - iv_log_arr(iv_mul((0.5, 0.5), (du_lo, du_hi)))[0])))
  sp1 = iv_mul((0.5, 0.5), iv_add((sa_all, sa_all), (a_row, a_row)))
  sp2 = iv_mul((0.5, 0.5), iv_add((sb_all, sb_all), (b_row, b_row)))
  ok_d = (sb_all + b_row) < dn(TWO_PI_IV[0] - 1e-6)
  sin_min_lo = np.minimum(iv_sin_arr((np.where(ok_d, sp1[0], 0.5), np.where(ok_d, sp1[1], 0.5)))[0],
              iv_sin_arr((np.where(ok_d, sp2[0], 0.5), np.where(ok_d, sp2[1], 0.5)))[0])
  D_max_hi = np.maximum(np.maximum(up(sb_all - a_row), up(b_row - sa_all)), 1e-15)
  ratio_lo = dn(dn(2.0 * sin_min_lo) / D_max_hi)
  ratio_s = np.where(ok_d & (ratio_lo > 1.0), ratio_lo, 1.0)
  Q_lo_d = np.where(ok_d & (ratio_lo > 1.0), dn(du_lo * iv_log_arr((ratio_s, ratio_s))[0]), 0.0)
  Q_lo = np.maximum(0.0, np.where(far_right, Q_lo_r, np.where(far_left, Q_lo_l, Q_lo_d)))
  Q_hi = np.where(far_right, Q_hi_r, np.where(far_left, Q_hi_l, Q_hi_d))
  prod_lo = dn(Q_lo * w_lo[1:][None, :]); prod_hi = up(Q_hi * w_hi[1:][None, :])
  R_lo = np.zeros((Ns, Nu)); R_hi = np.zeros((Ns, Nu))
  acc_l = np.zeros(Ns); acc_h = np.zeros(Ns)
  for k in range(Nu - 2, -1, -1):
    acc_l = dn(acc_l + prod_lo[:, k]); acc_h = up(acc_h + prod_hi[:, k])
    R_lo[:, k] = acc_l; R_hi[:, k] = acc_h
  tri_bound = up(c_hi[1:][None, :] * up(up(Q_hi / I_lo[1:][None, :]) + up(du_hi * R_hi[:, :-1])))
  M_lo_r = dn(dn(K_iv_pt(sa_r, b_r)[0] / I_hi[1:][None, :]) - R_hi[:, :-1])
  M_hi_r = up(up(K_iv_pt(sb_r, a_r)[1] / I_lo[1:][None, :]) - R_lo[:, 1:])
  iv_r = up(du_hi * up(c_hi[1:][None, :] * np.maximum(np.abs(M_lo_r), np.abs(M_hi_r))))
  M_lo_l = dn(dn(K_iv_pt(sb_l, a_l)[0] / I_hi[1:][None, :]) - R_hi[:, :-1])
  M_hi_l = up(up(K_iv_pt(sa_l, b_l)[1] / I_lo[1:][None, :]) - R_lo[:, 1:])
  iv_l = up(du_hi * up(c_hi[1:][None, :] * np.maximum(np.abs(M_lo_l), np.abs(M_hi_l))))
  bin_bound = np.where(far_right, np.minimum(tri_bound, iv_r), np.where(far_left, np.minimum(tri_bound, iv_l), tri_bound))
  sum_bins = np.zeros(Ns)
  for k in range(Nu - 1): sum_bins = up(sum_bins + bin_bound[:, k])
  u1 = u_edges[1]; sa_1d = s_edges[:-1]
  u1_o_sa = up(u1 / sa_1d)
  k_o_u = up(2.0 / dn(sa_1d * dn(1.0 - up(u1_o_sa * u1_o_sa))))
  bin0 = up(u1 * up(up(up(k_o_u / c_I) + R_hi[:, 0]) + up(up(info["sin_max"] / dn(c_I * c_I)) * k_o_u)))
  q_reg2 = float(np.max(up(up(sum_bins + bin0) / three_pi[0])))
  return max(q_reg1, q_reg2), q_reg1, q_reg2
def build_panels_spec():
  spec=[]
  for k in range(25):
    xb=X_MAX-k*1.4; xa=8.0 if k==24 else X_MAX-(k+1)*1.4
    spec.append((xb,xa,3.2,3.45,4.15,415,2.6,175))
  for k in range(7):
    xb=8.0-k*(5.0/7.0); xa=3.0 if k==6 else 8.0-(k+1)*(5.0/7.0)
    spec.append((xb,xa,4.0,4.5,5.6,355,3.3,145))
  for k in range(3):
    spec.append((3.0-k*0.5,2.5-k*0.5,2.9,3.3,4.2,460,2.9,165))
  for k in range(6):
    spec.append((1.5-k*0.25,1.25-k*0.25,2.5,2.8,3.6,535,2.5,195))
  return spec
PANELS_SPEC=build_panels_spec()

def fast_iv_to_ball(x_iv,B,S,invS_f):
  a,b=x_iv._mpi_
  s,m,e,_=a
  if m==0: lo=0
  else:
    sh=e+B
    lo=(-m<<sh if s else m<<sh) if sh>=0 else (-((m+(1<<(-sh))-1)>>(-sh)) if s else m>>(-sh))
  s,m,e,_=b
  if m==0: hi=0
  else:
    sh=e+B
    hi=(-m<<sh if s else m<<sh) if sh>=0 else (-(m>>(-sh)) if s else (m+(1<<(-sh))-1)>>(-sh))
  mid=(lo+hi)>>1; d=max(mid-lo,hi-mid)
  return mid,up_f((d+1)*invS_f)

def make_primal_pole_band(sth2_lo_iv,sth2_hi_iv,ctx,thresh=64.0,L=148):
  B=ctx["B"]; S=ctx["S"]; invS_iv=ctx["invS_iv"]; sf=1.0/S
  s2l=float(mp.mpf(sth2_lo_iv.a)); s2h=float(mp.mpf(sth2_hi_iv.b))
  inv_hi=1/sth2_hi_iv
  sm_th=[0]*(L+1); sm_ph=[0]*(L+1); lg_th=[0]*(L+1); lg_ph=[0]*(L+1)
  est=esp=elt=elp=0.0; didx=[]
  d2a=ctx["p_dr2_f"]; r4a=ctx["p_r4_f"]
  for j in range(P_POLES):
    dr2_j,r4_j,cpr_j,d2_j=ctx["pole_tuples"][j]
    df=float(d2a[j]); rf=float(r4a[j])
    if rf*s2h<=df/thresh:
      qi=(mp.iv.mpf(r4_j)*sth2_hi_iv)/mp.iv.mpf(dr2_j); qh=up_f(float(mp.mpf(qi.b)))
      qB,qr=fast_iv_to_ball(qi,B,S,ctx["invS_f"])
      aB=(cpr_j<<B)//dr2_j; bB=(aB*d2_j)//dr2_j
      ta,tb=aB,bB; sm_th[0]+=ta; sm_ph[0]+=tb
      ea=eb=sf; tah=abs(float(aB))*sf+sf; tbh=abs(float(bB))*sf+sf; est+=ea; esp+=eb
      for l in range(1,L+1):
        ta=-((ta*qB)>>B); tb=-((tb*qB)>>B); sm_th[l]+=ta; sm_ph[l]+=(l+1)*tb
        ea=ea*qh+tah*qr+sf; tah*=qh; eb=eb*qh+tbh*qr+sf; tbh*=qh
        est+=ea; esp+=(l+1)*eb
      iq=1.0/(1.0-qh); est+=tah*qh*iq; esp+=tbh*qh*((L+2)*iq+qh*iq*iq)
    elif df<=rf*s2l/thresh:
      di=mp.iv.mpf(r4_j)*sth2_lo_iv; qi=mp.iv.mpf(dr2_j)/di; qh=up_f(float(mp.mpf(qi.b)))
      qB,qr=fast_iv_to_ball(qi,B,S,ctx["invS_f"])
      ai=mp.iv.mpf(cpr_j)/di; aB,ar=fast_iv_to_ball(ai,B,S,ctx["invS_f"])
      bi=(ai*mp.iv.mpf(d2_j))/di; bB,br=fast_iv_to_ball(bi,B,S,ctx["invS_f"])
      ta,tb=aB,bB; lg_th[0]+=ta; lg_ph[0]+=tb
      ea,eb=ar,br; tah=abs(float(aB))*sf+ar; tbh=abs(float(bB))*sf+br; elt+=ea; elp+=eb
      for l in range(1,L+1):
        ta=-((ta*qB)>>B); tb=-((tb*qB)>>B); lg_th[l]+=ta; lg_ph[l]+=(l+1)*tb
        ea=ea*qh+tah*qr+sf; tah*=qh; eb=eb*qh+tbh*qr+sf; tbh*=qh
        elt+=ea; elp+=(l+1)*eb
      iq=1.0/(1.0-qh); elt+=tah*qh*iq; elp+=tbh*qh*((L+2)*iq+qh*iq*iq)
    else: didx.append(j)
  for arr in (sm_th,sm_ph,lg_th,lg_ph):
    while len(arr)>1 and arr[-1]==0: arr.pop()
  return (sm_th,sm_ph,lg_th,lg_ph,inv_hi,sth2_lo_iv,est*1.1,esp*1.1,elt*1.1,elp*1.1,
          [abs(float(c))*sf for c in sm_th],[abs(float(c))*sf for c in sm_ph],
          [abs(float(c))*sf for c in lg_th],[abs(float(c))*sf for c in lg_ph],
          [ctx["pole_tuples"][j] for j in didx],np.array(didx,dtype=np.int64) if didx else np.zeros(0,dtype=np.int64))

def eval_theta_phi_banded(t_iv,ex_iv,ctx,pb):
  B=ctx["B"]; S=ctx["S"]; S2=ctx["S2"]; invS=ctx["invS_iv"]; invSf=ctx["invS_f"]
  mus=ctx["mus_iv"]; pi_iv=mp.iv.pi
  ex2=ex_iv*ex_iv; i1p=1/(1+ex2); sth=(2*ex_iv)*i1p; cth=(1-ex2)*i1p
  tsth=2*sth; sth2=sth*sth; st=tsth*cth; ct=1-2*sth2; phf=(pi_iv-t_iv)/2
  l2s=mp.iv.log(tsth)
  z1r=[]; z1i=[]; z1rad=[]; z1abs=[]
  for j in range(R_MU):
    piv=mp.iv.exp(mus[j]*l2s); ang=mus[j]*phf
    zr=piv*mp.iv.cos(ang); zi=piv*mp.iv.sin(ang)
    mr,rr=fast_iv_to_ball(zr,B,S,invSf); mi,ri=fast_iv_to_ball(zi,B,S,invSf)
    z1r.append(mr); z1i.append(mi); z1rad.append(up_f((rr+ri)*1.0001))
    z1abs.append(up_f((float(mp.mpf(abs(zr).b))+float(mp.mpf(abs(zi).b)))*1.0001))
  mn=ctx["m_nodes"]; NM=len(mn)
  mre=[0]*NM; mim=[0]*NM; mrad=[0.0]*NM; mabs=[0.0]*NM; mre[0]=S; mabs[0]=1.0
  for k in range(1,NM):
    _,pid,j=mn[k]; pr,pi_=mre[pid],mim[pid]; zr,zi=z1r[j],z1i[j]
    mre[k]=(pr*zr-pi_*zi)>>B; mim[k]=(pr*zi+pi_*zr)>>B
    rp,rz=mrad[pid],z1rad[j]; ap,az=mabs[pid],z1abs[j]
    rn=(ap*rz+az*rp+2.0*rp*rz+2.0*invSf)*1.0000001
    mrad[k]=rn; mabs[k]=(ap*az+2.0*rn)*1.0000001
  w1r=tsth*sth; w1i=tsth*cth
  wre=[S]; wim=[0]; wrad=[0.0]; wabs=[1.0]; wrc=mp.iv.mpf(1); wic=mp.iv.mpf(0)
  for _ in range(ctx["max_n_int"]):
    wrc,wic=wrc*w1r-wic*w1i,wrc*w1i+wic*w1r
    mr,rr=fast_iv_to_ball(wrc,B,S,invSf); mi,ri=fast_iv_to_ball(wic,B,S,invSf)
    wre.append(mr); wim.append(mi); wrad.append(up_f((rr+ri)*1.0001))
    wabs.append(up_f((float(mp.mpf(abs(wrc).b))+float(mp.mpf(abs(wic).b)))*1.0001))
  gt=0; gtr=0.0; gpr=gpi=0; gprad=0.0; FU=1.0000001
  for mid,items in ctx["g_groups"].items():
    ptr=pti=0; ptR=ptA=0.0; ppr=ppi=0; ppR=ppA=0.0
    for ni,cB,acB,acr,cfa,aca in items:
      wr,wi,wR,wA=wre[ni],wim[ni],wrad[ni],wabs[ni]
      ptr+=(cB*wr)>>B; pti+=(cB*wi)>>B; ptR=(ptR+cfa*wR+2.0*invSf)*FU; ptA=(ptA+cfa*wA)*FU
      ppr+=(acB*wr)>>B; ppi+=(acB*wi)>>B; ppR=(ppR+aca*wR+wA*acr+acr*wR+2.0*invSf)*FU; ppA=(ppA+aca*wA)*FU
    mr,mi,mR,mA=mre[mid],mim[mid],mrad[mid],mabs[mid]
    gt+=(mr*pti+mi*ptr)>>B; gtr=(gtr+mA*ptR+ptA*mR+2.0*mR*ptR+2.0*invSf)*FU
    gpr+=(mr*ppr-mi*ppi)>>B; gpi+=(mr*ppi+mi*ppr)>>B; gprad=(gprad+mA*ppR+ppA*mR+2.0*mR*ppR+2.0*invSf)*FU
  gth=int_ball_to_iv(gt,up_f(gtr*1.01),invS)
  gph=(int_ball_to_iv(gpr,up_f(gprad*1.01),invS)*cth+int_ball_to_iv(gpi,up_f(gprad*1.01),invS)*sth)/tsth
  sm_th,sm_ph,lg_th,lg_ph,inv_hi,v_lo,est,esp,elt,elp,smta,smpa,lgta,lgpa,dtup,didx=pb
  pt=pp=0; rt=est+elt; rp=esp+elp
  if len(sm_th)>1 or sm_th[0] or len(sm_ph)>1 or sm_ph[0]:
    uB,uR=fast_iv_to_ball(sth2*inv_hi,B,S,invSf)
    at=0; ap=0
    for c in reversed(sm_th): at=((at*uB)>>B)+c
    for c in reversed(sm_ph): ap=((ap*uB)>>B)+c
    pt+=at; pp+=ap
    et=ep=sa=spa=0.0
    for ca in reversed(smta): et+=sa*uR+invSf; sa+=ca
    for ca in reversed(smpa): ep+=spa*uR+invSf; spa+=ca
    rt+=et; rp+=ep
  if len(lg_th)>1 or lg_th[0] or len(lg_ph)>1 or lg_ph[0]:
    vB,vR=fast_iv_to_ball(v_lo/sth2,B,S,invSf)
    at=0; ap=0
    for c in reversed(lg_th): at=((at*vB)>>B)+c
    for c in reversed(lg_ph): ap=((ap*vB)>>B)+c
    at=(at*vB)>>B; v2=(vB*vB)>>B; ap=(ap*v2)>>B; pt+=at; pp+=ap
    et=ep=sa=spa=0.0
    for ca in reversed(lgta): et+=sa*vR+invSf; sa+=ca
    for ca in reversed(lgpa): ep+=spa*vR+invSf; spa+=ca
    rt+=et+sa*vR+invSf; rp+=ep+2.0*spa*vR+invSf
  if dtup:
    sB,sR=fast_iv_to_ball(sth2,B,S,invSf); dt=dp=0
    for dr2_j,r4_j,cpr_j,d2_j in dtup:
      den=dr2_j+((r4_j*sB)>>B); iv=S2//den; b=(cpr_j*iv)>>B; dt+=b; dp+=(((b*iv)>>B)*d2_j)>>B
    pt+=dt; pp+=dp
    s2l=dn_f(float(mp.mpf(sth2.a)))
    ed=up(up(4.0*ctx["p_r_f"][didx]*sR)+invSf)
    dl=dn(dn(ctx["p_dr2_f"][didx]+dn(ctx["p_r4_f"][didx]*s2l))-ed)
    assert np.all(dl>0.0)
    ei=up(up(ed/dn(dl*dl))+invSf); ih=up(1.0/dl); cpa=ctx["p_cpr_abs_a"][didx]
    eb=up(up(cpa*ei)+invSf); bh=up(up(cpa*ih)+eb)
    ebi=up(up(bh*ei)+up(ih*eb)+up(eb*ei)+invSf); ep_=up(up(ctx["p_d2_f"][didx]*ebi)+invSf)
    sfac=1.0+len(didx)*2.0e-15; rt+=up_f(float(np.sum(eb))*sfac); rp+=up_f(float(np.sum(ep_))*sfac)
  pth=int_ball_to_iv(pt,up_f(rt*1.01),invS)*st; pph=int_ball_to_iv(pp,up_f(rp*1.01),invS)*st
  tcB,tcR=fast_iv_to_ball(2*ct,B,S,invSf); u1=u2=v1=v2=0
  for ak,nak in ctx["s_rev"]:
    u0=((tcB*u1)>>B)-u2+ak; u2=u1; u1=u0
    v0=((tcB*v1)>>B)-v2+nak; v2=v1; v1=v0
  assert up_f(tcR*(M_SIN*(M_SIN+1)*0.5))<0.009
  eu=up_f(up_f(up_f(tcR*ctx["C_clen_u"])+ctx["C_clen_u0"])*1.01)
  ev=up_f(up_f(up_f(tcR*ctx["C_clen_v"])+ctx["C_clen_v0"])*1.01)
  return pi_iv/6-t_iv/6+gth+pth+int_ball_to_iv(u1,eu,invS)*st,gph+pph+int_ball_to_iv(v1,ev,invS)*st
def _build_adj_pole_band(poles, coeffs_iv, s_lo_iv, s_hi_iv, is_trough, B, invS_iv, invS_f, thresh=16.0, L=105):
  """Exact banded geometric series for sum c_j * W / (W + t_j) on a panel.
  For crest poles: W = 1 - e^{is}, |W| = 2 sin(s/2).
  For trough poles: W = 1 + e^{is}, |W| = 2 cos(s/2).
  Requires |W_hi| / |W_lo| <= 4 (true on all our panels with width <= 1.4 or dyadic trough!).
  """
  S = 1 << B
  if is_trough:
    W_lo_iv = 2 * mp.iv.cos(s_hi_iv / 2)
    W_hi_iv = 2 * mp.iv.cos(s_lo_iv / 2)
  else:
    W_lo_iv = 2 * mp.iv.sin(s_lo_iv / 2)
    W_hi_iv = 2 * mp.iv.sin(s_hi_iv / 2)
  W_lo_f = float(mp.mpf(W_lo_iv.a))
  W_hi_f = float(mp.mpf(W_hi_iv.b))
  W_ref = math.sqrt(max(W_lo_f * W_hi_f, 1e-300))
  A_exp = math.frexp(W_ref)[1] - 1  # scale = 2^A_exp
  scale_iv = mp.iv.mpf(2) ** A_exp
  inv_scale_iv = mp.iv.mpf(2) ** (-A_exp)
  w_lo_s = float(mp.mpf((W_lo_iv * inv_scale_iv).a))
  w_hi_s = float(mp.mpf((W_hi_iv * inv_scale_iv).b))
  pW = [0] * (L + 1); dpW = [0] * (L + 1)
  pWi = [0] * (L + 1); dpWi = [0] * (L + 1)
  e_pW = [0.0] * (L + 1); e_dpW = [0.0] * (L + 1)
  e_pWi = [0.0] * (L + 1); e_dpWi = [0.0] * (L + 1)
  rem_sm_F = 0.0; rem_sm_d = 0.0
  rem_lg_F = 0.0; rem_lg_d = 0.0
  direct = []
  for (man, sh), c_iv in zip(poles, coeffs_iv):
    t_iv = mp.iv.mpf(man) * (mp.iv.mpf(2) ** (-sh))
    ts_iv = t_iv * inv_scale_iv
    ts_lo = float(mp.mpf(ts_iv.a))
    ts_hi = float(mp.mpf(ts_iv.b))
    c_B_m = int(mp.nint(mp.mpf(c_iv.mid) * S))
    c_B_v = mp.iv.mpf(c_B_m) * invS_iv
    c_rad = float(mp.mpf(max(abs(c_iv.a - c_B_v).b, abs(c_iv.b - c_B_v).b)))
    c_abs = abs(float(mp.mpf(c_iv.mid))) + c_rad
    if ts_lo >= thresh * w_hi_s:
      ip_iv = mp.iv.mpf(1) / ts_iv
      ip_hi = float(mp.mpf(ip_iv.b)) * 1.0001
      ip_B_m = int(mp.nint(mp.mpf(ip_iv.mid) * S))
      ip_B_v = mp.iv.mpf(ip_B_m) * invS_iv
      ip_rad = float(mp.mpf(max(abs(ip_iv.a - ip_B_v).b, abs(ip_iv.b - ip_B_v).b)))
      tm = (c_B_m * ip_B_m) >> B
      pW[1] += tm; dpW[1] += tm
      t_hi = c_abs * ip_hi
      et = c_rad * ip_hi + c_abs * ip_rad + invS_f
      e_pW[1] += et; e_dpW[1] += et
      for l in range(2, L + 1):
        tm = -((tm * ip_B_m) >> B)
        pW[l] += tm; dpW[l] += l * tm
        et = et * ip_hi + t_hi * ip_rad + invS_f
        t_hi *= ip_hi
        e_pW[l] += et; e_dpW[l] += l * et
      q_hi = ip_hi * w_hi_s * 1.0001
      assert q_hi < 0.5, f"Bad small-W q_hi={q_hi}"
      inv1mq = 1.0 / (1.0 - q_hi)
      tL = t_hi * (w_hi_s ** L)
      rem_sm_F += tL * q_hi * inv1mq
      rem_sm_d += tL * q_hi * ((L + 1) * inv1mq + q_hi * inv1mq * inv1mq)
    elif w_lo_s >= thresh * ts_hi:
      pf_hi = ts_hi * 1.0001
      pf_B_m = int(mp.nint(mp.mpf(ts_iv.mid) * S))
      pf_B_v = mp.iv.mpf(pf_B_m) * invS_iv
      pf_rad = float(mp.mpf(max(abs(ts_iv.a - pf_B_v).b, abs(ts_iv.b - pf_B_v).b)))
      pWi[0] += c_B_m
      e_pWi[0] += c_rad
      tm = c_B_m
      t_hi = c_abs; et = c_rad
      for l in range(1, L + 1):
        tm = -((tm * pf_B_m) >> B)
        pWi[l] += tm; dpWi[l] += (-l) * tm
        et = et * pf_hi + t_hi * pf_rad + invS_f
        t_hi *= pf_hi
        e_pWi[l] += et; e_dpWi[l] += l * et
      inv_wlo = 1.0 / w_lo_s
      q_hi = pf_hi * inv_wlo * 1.0001
      assert q_hi < 0.5, f"Bad large-W q_hi={q_hi}"
      inv1mq = 1.0 / (1.0 - q_hi)
      tL = t_hi * (inv_wlo ** L)
      rem_lg_F += tL * q_hi * inv1mq
      rem_lg_d += tL * q_hi * ((L + 1) * inv1mq + q_hi * inv1mq * inv1mq)
    else:
      direct.append((ts_iv, c_iv, t_iv))
  sf = 1.0 / S
  def horner_env(coeffs, errs, r_max):
    ea = 0.0; ca = 0.0; rp = 1.0; err_c = 0.0
    for c, e in zip(coeffs, errs):
      err_c += e * rp
      rp *= r_max
    return err_c, [abs(float(c)) * sf for c in coeffs]
  ec_pW, abs_pW = horner_env(pW, e_pW, w_hi_s)
  ec_dpW, abs_dpW = horner_env(dpW, e_dpW, w_hi_s)
  inv_wlo = 1.0 / w_lo_s
  ec_pWi, abs_pWi = horner_env(pWi, e_pWi, inv_wlo)
  ec_dpWi, abs_dpWi = horner_env(dpWi, e_dpWi, inv_wlo)
  while len(pW) > 1 and pW[-1] == 0 and dpW[-1] == 0:
    pW.pop(); dpW.pop(); abs_pW.pop(); abs_dpW.pop()
  while len(pWi) > 1 and pWi[-1] == 0 and dpWi[-1] == 0:
    pWi.pop(); dpWi.pop(); abs_pWi.pop(); abs_dpWi.pop()
  d_prep = []
  for ts_iv, c_iv, t_iv in direct:
    tB = int(mp.nint(mp.mpf(ts_iv.mid) * S))
    cB = int(mp.nint(mp.mpf(c_iv.mid) * S))
    tv = mp.iv.mpf(tB) * invS_iv
    cv = mp.iv.mpf(cB) * invS_iv
    tr = float(mp.mpf(max(abs(ts_iv.a - tv).b, abs(ts_iv.b - tv).b)))
    cr = float(mp.mpf(max(abs(c_iv.a - cv).b, abs(c_iv.b - cv).b)))
    d_prep.append((tB, cB, tr, cr, abs(float(mp.mpf(c_iv.mid))) + cr, float(mp.mpf(ts_iv.b))))
  return {
    "A_exp": A_exp, "scale_iv": scale_iv, "inv_scale_iv": inv_scale_iv,
    "w_hi_s": w_hi_s, "inv_wlo": inv_wlo,
    "pW": pW, "dpW": dpW, "pWi": pWi, "dpWi": dpWi,
    "abs_pW": abs_pW, "abs_dpW": abs_dpW, "abs_pWi": abs_pWi, "abs_dpWi": abs_dpWi,
    "base_err_F": (ec_pW + ec_pWi + rem_sm_F + rem_lg_F) * 1.05,
    "base_err_d": (ec_dpW + ec_dpWi + rem_sm_d + rem_lg_d) * 1.05,
    "has_sm": len(pW) > 1 or pW[0] != 0,
    "has_lg": len(pWi) > 1 or pWi[0] != 0,
    "direct": d_prep,
  }
def _eval_adj_pole_band(Wr_iv, Wi_iv, band, B, invS_iv, invS_f):
  """Evaluate sum c_j W/(W+t_j) and sum c_j W t_j/(W+t_j)^2 in B-bit integer ball arithmetic."""
  S = 1 << B
  S2 = 1 << (2 * B)
  is_iv = band["inv_scale_iv"]
  ur_iv = Wr_iv * is_iv; ui_iv = Wi_iv * is_iv
  ur_B = int(mp.nint(mp.mpf(ur_iv.mid) * S))
  ui_B = int(mp.nint(mp.mpf(ui_iv.mid) * S))
  ur_v = mp.iv.mpf(ur_B) * invS_iv; ui_v = mp.iv.mpf(ui_B) * invS_iv
  u_rad = float(mp.mpf(max(abs(ur_iv.a - ur_v).b, abs(ur_iv.b - ur_v).b) +
            max(abs(ui_iv.a - ui_v).b, abs(ui_iv.b - ui_v).b)))
  u_abs = math.hypot(float(mp.mpf(ur_iv.mid)), float(mp.mpf(ui_iv.mid))) + u_rad
  Fr = 0; Fi = 0; dr = 0; di = 0
  err_F = band["base_err_F"]
  err_d = band["base_err_d"]
  def horner_c(coeffs, abs_c, xr, xi, x_abs, x_rad):
    rr = 0; ri = 0
    ea = 0.0; aa = 0.0
    for k in range(len(coeffs) - 1, -1, -1):
      rr, ri = ((rr * xr - ri * xi) >> B) + coeffs[k], ((rr * xi + ri * xr) >> B) + (0)
      ea = ea * x_abs + aa * x_rad + 2.0 * invS_f
      aa = aa * x_abs + abs_c[k]
    return rr, ri, ea
  if band["has_sm"]:
    a1, b1, e1 = horner_c(band["pW"], band["abs_pW"], ur_B, ui_B, u_abs, u_rad)
    a2, b2, e2 = horner_c(band["dpW"], band["abs_dpW"], ur_B, ui_B, u_abs, u_rad)
    Fr += a1; Fi += b1; dr += a2; di += b2
    err_F += e1; err_d += e2
  if band["has_lg"]:
    um2 = ur_iv * ur_iv + ui_iv * ui_iv
    vr_iv = ur_iv / um2; vi_iv = -ui_iv / um2
    vr_B = int(mp.nint(mp.mpf(vr_iv.mid) * S))
    vi_B = int(mp.nint(mp.mpf(vi_iv.mid) * S))
    vr_v = mp.iv.mpf(vr_B) * invS_iv; vi_v = mp.iv.mpf(vi_B) * invS_iv
    v_rad = float(mp.mpf(max(abs(vr_iv.a - vr_v).b, abs(vr_iv.b - vr_v).b) +
              max(abs(vi_iv.a - vi_v).b, abs(vi_iv.b - vi_v).b)))
    v_abs = math.hypot(float(mp.mpf(vr_iv.mid)), float(mp.mpf(vi_iv.mid))) + v_rad
    a1, b1, e1 = horner_c(band["pWi"], band["abs_pWi"], vr_B, vi_B, v_abs, v_rad)
    a2, b2, e2 = horner_c(band["dpWi"], band["abs_dpWi"], vr_B, vi_B, v_abs, v_rad)
    Fr += a1; Fi += b1; dr += a2; di += b2
    err_F += e1; err_d += e2
  if band["direct"]:
    ui2_B = ui_B * ui_B
    for tB, cB, tr, cr, c_abs, t_hi in band["direct"]:
      sr = ur_B + tB
      den2 = (sr * sr + ui2_B) >> B
      inv_d2 = S2 // den2
      invr = (sr * inv_d2) >> B
      invi = (-ui_B * inv_d2) >> B
      qr = (ur_B * invr - ui_B * invi) >> B
      qi = (ur_B * invi + ui_B * invr) >> B
      Fr += (cB * qr) >> B
      Fi += (cB * qi) >> B
      tqr = (tB * qr) >> B
      tqi = (tB * qi) >> B
      dr += (cB * ((tqr * invr - tqi * invi) >> B)) >> B
      di += (cB * ((tqr * invi + tqi * invr) >> B)) >> B
      d_lo = max(abs(float(mp.mpf((ur_iv + t_hi).a))), abs(float(mp.mpf(ui_iv.a))))
      if float(mp.mpf(ur_iv.a)) + float(tB) / S > 0:
        d_lo = math.hypot(max(0.0, float(mp.mpf(ur_iv.a)) + float(tB) / S - u_rad - tr),
                 max(0.0, abs(float(mp.mpf(ui_iv.mid))) - u_rad))
      e_u = u_rad + tr + 4.0 * invS_f
      inv_lo = 1.0 / max(d_lo, 1e-30)
      q_hi = u_abs * inv_lo
      e_inv = e_u * inv_lo * inv_lo + 4.0 * invS_f
      e_q = u_rad * inv_lo + u_abs * e_inv + u_rad * e_inv + 4.0 * invS_f
      err_F += c_abs * e_q + cr * q_hi + 4.0 * invS_f
      e_d = (t_hi * (e_q * inv_lo + q_hi * e_inv) + tr * q_hi * inv_lo) * c_abs + cr * t_hi * q_hi * inv_lo + 8.0 * invS_f
      err_d += e_d
  rF = mp.iv.mpf([-err_F * 1.1, err_F * 1.1])
  rd = mp.iv.mpf([-err_d * 1.1, err_d * 1.1])
  return (
    mp.iv.mpf(Fr) * invS_iv + rF,
    mp.iv.mpf(Fi) * invS_iv + rF,
    mp.iv.mpf(dr) * invS_iv + rd,
    mp.iv.mpf(di) * invS_iv + rd,
  )
def init_fast_adj_ctx(actx):
  """Add exact B_adj-bit integer tables for G_{M0}, osc, real, and Clenshaw Fourier."""
  B = actx["B"]
  S = 1 << B
  invS = actx["invS"]
  invS_f = float(mp.mpf(invS.b)) * 1.0001
  def to_B(x_iv):
    m = int(mp.nint(mp.mpf(x_iv.mid) * S))
    v = mp.iv.mpf(m) * invS
    rad = float(mp.mpf(max(abs(x_iv.a - v).b, abs(x_iv.b - v).b)))
    return m, rad, abs(float(mp.mpf(x_iv.mid))) + rad
  actx["invS_f"] = invS_f
  actx["adj_c0_B"] = to_B(actx["adj_c0_iv"])
  actx["ta_B"] = [to_B(x) for x in actx["ta_iv"]]
  actx["omg_B"] = to_B(actx["omg_iv"])
  osc_B = []
  ca_osc = actx["ca_osc_iv"]
  for idx, (n0, n1, n2, n3, a_iv) in enumerate(actx["osc_exps"]):
    cc = to_B(ca_osc[2 * idx])
    cs = to_B(ca_osc[2 * idx + 1])
    aB = to_B(a_iv)
    osc_B.append((n0, n1, n2, n3, cc, cs, aB))
  actx["osc_B"] = osc_B
  real_B = []
  ca_real = actx["ca_real_iv"]
  for idx, (n0, n1, n2, n3, a_iv) in enumerate(actx["real_exps"]):
    cB = to_B(ca_real[idx])
    caB = to_B(ca_real[idx] * a_iv)
    real_B.append((n0, n1, n2, n3, cB, caB))
  actx["real_B"] = real_B
  D_A = actx["D_A"]
  f_rev = []
  Cu = Cu0 = Cv = Cv0 = 0.0
  for k in range(D_A, 0, -1):
    cB, crad, cabs = to_B(actx["ca_four_iv"][k])
    f_rev.append((cB, k * cB))
    Cu += k * cabs; Cu0 += k * (crad + invS_f)
    Cv += k * k * cabs; Cv0 += k * k * (k * crad + invS_f)
  actx["f_rev"] = f_rev
  actx["C_clen_u"] = Cu * 1.01; actx["C_clen_u0"] = Cu0 * 1.01
  actx["C_clen_v"] = Cv * 1.01; actx["C_clen_v0"] = Cv0 * 1.01
  actx["ta_abs"] = [float(mp.mpf(abs(x).b)) for x in actx["ta_iv"]]
  actx["c0_abs"] = float(mp.mpf(abs(actx["adj_c0_iv"]).b))
  actx["omg_hi"] = float(mp.mpf(actx["omg_iv"].b))
  actx["osc_ell"] = [
    (float(mp.mpf(a_iv.a)), float(mp.mpf(a_iv.b)),
    float(mp.mpf(abs(ca_osc[2 * idx]).b)), float(mp.mpf(abs(ca_osc[2 * idx + 1]).b)))
    for idx, (_, _, _, _, a_iv) in enumerate(actx["osc_exps"])
  ]
  actx["real_ell"] = [
    (float(mp.mpf(a_iv.a)), float(mp.mpf(a_iv.b)), float(mp.mpf(abs(ca_real[idx]).b)))
    for idx, (_, _, _, _, a_iv) in enumerate(actx["real_exps"])
  ]
  actx["cp_ell"] = [
    (float(mp.mpf(c.b if c.b > -c.a else -c.a)), float(mp.mpf(t.a)), float(mp.mpf(t.b)))
    for c, t in zip(actx["ca_cp_iv"], actx["cpoles_iv"])
  ]
  actx["tp_ell"] = [
    (float(mp.mpf(c.b if c.b > -c.a else -c.a)), float(mp.mpf(t.a)), float(mp.mpf(t.b)))
    for c, t in zip(actx["ca_tp_iv"], actx["tpoles_iv"])
  ]
  actx["four_abs"] = [float(mp.mpf(abs(x).b)) for x in actx["ca_four_iv"]]
  actx["cp_ell"] = [(float(mp.mpf(abs(c).b)), float(mp.mpf(t.a)), float(mp.mpf(t.b)))
           for c, t in zip(actx["ca_cp_iv"], actx["cpoles_iv"])]
  actx["tp_ell"] = [(float(mp.mpf(abs(c).b)), float(mp.mpf(t.a)), float(mp.mpf(t.b)))
           for c, t in zip(actx["ca_tp_iv"], actx["tpoles_iv"])]
  return actx
def _to_ball(x_iv, S, invS_iv):
  m = int(mp.nint(mp.mpf(x_iv.mid) * S))
  v = mp.iv.mpf(m) * invS_iv
  r = float(mp.mpf(max(abs(x_iv.a - v).b, abs(x_iv.b - v).b)))
  return m, r, abs(float(mp.mpf(x_iv.mid))) + r
def eval_F_dF_int(s_iv, actx, band_cp, band_tp, eval_pole_fn):
  """Exact B_adj-bit integer ball evaluation of (Fr, Fi, zFr, zFi) at s_iv in (0, pi)."""
  B = actx["B"]; S = actx["S"]; invS = actx["invS"]; invS_f = actx["invS_f"]
  old_dps = mp.iv.dps
  mp.iv.dps = min(old_dps, 125)
  try:
    pi_iv = mp.iv.pi
    sh_iv = mp.iv.sin(s_iv / 2); ch_iv = mp.iv.cos(s_iv / 2)
    cz_iv = 1 - 2 * sh_iv * sh_iv; sz_iv = 2 * sh_iv * ch_iv
    wr_iv = 2 * sh_iv * sh_iv; wi_iv = -sz_iv
    z1r_iv = 2 * ch_iv * ch_iv; z1i_iv = sz_iv
    rho_iv = 2 * sh_iv; lrho_iv = mp.iv.log(rho_iv); argw_iv = -(pi_iv - s_iv) / 2
    lz1r_iv = mp.iv.log(2 * ch_iv); lz1i_iv = s_iv / 2
    def cmul(a, b):
      ar, ai, ra, aa = a; br, bi, rb, ab = b
      rr = (ar * br - ai * bi) >> B
      ri = (ar * bi + ai * br) >> B
      rn = (aa * rb + ab * ra + 2.0 * ra * rb + 2.0 * invS_f) * 1.000001
      an = (aa * ab + 2.0 * rn) * 1.000001
      return (rr, ri, rn, an)
    def to_cb(xr_iv, xi_iv):
      mr, rr, _ = _to_ball(xr_iv, S, invS)
      mi, ri, _ = _to_ball(xi_iv, S, invS)
      rn = (rr + ri) * 1.0001
      an = (abs(float(mp.mpf(xr_iv.mid))) + abs(float(mp.mpf(xi_iv.mid))) + rn) * 1.0001
      return (mr, mi, rn, an)
    def cpow_w(a_iv):
      mag = mp.iv.exp(a_iv * lrho_iv); ang = a_iv * argw_iv
      return to_cb(mag * mp.iv.cos(ang), mag * mp.iv.sin(ang))
    def mk_pows(cval, kmax):
      out = [(S, 0, 0.0, 1.0)]
      cur = out[0]
      for _ in range(kmax):
        cur = cmul(cur, cval)
        out.append(cur)
      return out
    w_cb = to_cb(wr_iv, wi_iv)
    z1_cb = to_cb(z1r_iv, z1i_iv)
    cz_cb = to_cb(cz_iv, sz_iv)
    lz1_cb = to_cb(lz1r_iv, lz1i_iv)
    ta_B = actx["ta_B"]; M0 = actx["M0"]
    Gm_r, Gm_i, Gm_rad, Gm_abs = ta_B[M0][0], 0, ta_B[M0][1], ta_B[M0][2]
    dGm_r = dGm_i = 0; dGm_rad = dGm_abs = 0.0
    for m in range(M0 - 1, -1, -1):
      dr, di, drad, dabs = cmul((dGm_r, dGm_i, dGm_rad, dGm_abs), z1_cb)
      dGm_r = dr + Gm_r; dGm_i = di + Gm_i
      dGm_rad = (drad + Gm_rad) * 1.000001
      dGm_abs = (dabs + Gm_abs) * 1.000001
      gr, gi, grad, gabs = cmul((Gm_r, Gm_i, Gm_rad, Gm_abs), z1_cb)
      Gm_r = gr + ta_B[m][0]; Gm_i = gi
      Gm_rad = (grad + ta_B[m][1]) * 1.000001
      Gm_abs = (gabs + ta_B[m][2]) * 1.000001
    G_cb = (Gm_r, Gm_i, Gm_rad, Gm_abs)
    dG_cb = (dGm_r, dGm_i, dGm_rad, dGm_abs)
    GL = cmul(G_cb, lz1_cb)
    Fr_i = actx["adj_c0_B"][0] + GL[0]; Fi_i = GL[1]
    Frad = (actx["adj_c0_B"][1] + GL[2]) * 1.000001
    zdG = cmul(cz_cb, dG_cb)
    zdGL = cmul(zdG, lz1_cb)
    sz1_cb = to_cb(mp.iv.mpf("0.5"), sh_iv / (2 * ch_iv))
    Gsz1 = cmul(G_cb, sz1_cb)
    zFr_i = zdGL[0] + Gsz1[0]; zFi_i = zdGL[1] + Gsz1[1]
    zFrad = (zdGL[2] + Gsz1[2]) * 1.000001
    max_n = actx["max_n"]
    wp = mk_pows(w_cb, max_n[0])
    m1p = mk_pows(cpow_w(actx["mus_iv"][0]), max_n[1])
    m2p = mk_pows(cpow_w(actx["mus_iv"][1]), max_n[2])
    m3p = mk_pows(cpow_w(actx["mus_iv"][2]), max_n[3])
    omg_iv = actx["omg_iv"]
    ep = mp.iv.exp(-omg_iv * argw_iv); em = mp.iv.exp(omg_iv * argw_iv)
    olr = omg_iv * lrho_iv; co, so = mp.iv.cos(olr), mp.iv.sin(olr)
    wiw = to_cb(ep * co, ep * so)
    wmiw = to_cb(em * co, -em * so)
    omg_B, omg_rad, omg_abs = actx["omg_B"]
    dGr_i = dGi_i = 0; dGrad = 0.0
    for n0, n1, n2, n3, cc, cs, aB in actx["osc_B"]:
      a_cb = wp[n0]
      if n1: a_cb = cmul(a_cb, m1p[n1])
      if n2: a_cb = cmul(a_cb, m2p[n2])
      if n3: a_cb = cmul(a_cb, m3p[n3])
      p_ = cmul(a_cb, wiw)
      m_ = cmul(a_cb, wmiw)
      bcr = (p_[0] + m_[0]) >> 1; bci = (p_[1] + m_[1]) >> 1
      bsr = (p_[1] - m_[1]) >> 1; bsi = (m_[0] - p_[0]) >> 1
      br = (p_[2] + m_[2]) * 0.5 + invS_f
      ba = (p_[3] + m_[3]) * 0.5 + invS_f
      cc_v, cc_r, cc_a = cc; cs_v, cs_r, cs_a = cs
      Fr_i += ((cc_v * bcr + cs_v * bsr) >> B)
      Fi_i += ((cc_v * bci + cs_v * bsi) >> B)
      Frad += (cc_a + cs_a) * br + (cc_r + cs_r) * ba + 2.0 * invS_f
      a_v, a_r, a_a = aB
      npr = (a_v * p_[0] - omg_B * p_[1]) >> B
      npi = (a_v * p_[1] + omg_B * p_[0]) >> B
      nmr = (a_v * m_[0] + omg_B * m_[1]) >> B
      nmi = (a_v * m_[1] - omg_B * m_[0]) >> B
      pr_rad = ((a_a + omg_abs) * p_[2] + (a_r + omg_rad) * p_[3] + 2.0 * invS_f)
      mr_rad = ((a_a + omg_abs) * m_[2] + (a_r + omg_rad) * m_[3] + 2.0 * invS_f)
      p_abs_d = (a_a + omg_abs) * p_[3] + pr_rad
      m_abs_d = (a_a + omg_abs) * m_[3] + mr_rad
      dGr_i += ((cc_v * ((npr + nmr) >> 1) + cs_v * ((npi - nmi) >> 1)) >> B)
      dGi_i += ((cc_v * ((npi + nmi) >> 1) + cs_v * ((nmr - npr) >> 1)) >> B)
      dGrad += (cc_a + cs_a) * ((pr_rad + mr_rad) * 0.5 + invS_f) + (cc_r + cs_r) * ((p_abs_d + m_abs_d) * 0.5 + invS_f) + 2.0 * invS_f
    for n0, n1, n2, n3, cB, caB in actx["real_B"]:
      a_cb = wp[n0]
      if n1: a_cb = cmul(a_cb, m1p[n1])
      if n2: a_cb = cmul(a_cb, m2p[n2])
      if n3: a_cb = cmul(a_cb, m3p[n3])
      cv, cr, ca = cB; cav, car, caa = caB
      Fr_i += (cv * a_cb[0]) >> B; Fi_i += (cv * a_cb[1]) >> B
      Frad += ca * a_cb[2] + cr * a_cb[3] + invS_f
      dGr_i += (cav * a_cb[0]) >> B; dGi_i += (cav * a_cb[1]) >> B
      dGrad += caa * a_cb[2] + car * a_cb[3] + invS_f
    cpr, cpi, cpdr, cpdi = eval_pole_fn(wr_iv, wi_iv, band_cp, B, invS, invS_f)
    tpr, tpi, tpdr, tpdi = eval_pole_fn(z1r_iv, z1i_iv, band_tp, B, invS, invS_f)
    two_cz_B, tcz_rad, _ = _to_ball(2 * cz_iv, S, invS)
    u1 = u2 = v1 = v2 = 0
    for ck_B, kck_B in actx["f_rev"]:
      u0 = ((two_cz_B * u1) >> B) - u2 + ck_B
      u2 = u1; u1 = u0
      v0 = ((two_cz_B * v1) >> B) - v2 + kck_B
      v2 = v1; v1 = v0
    D_A = actx["D_A"]
    assert tcz_rad * (D_A * (D_A + 1) * 0.5) < 0.009
    eu = (tcz_rad * actx["C_clen_u"] + actx["C_clen_u0"]) * 1.01
    ev = (tcz_rad * actx["C_clen_v"] + actx["C_clen_v0"]) * 1.01
    u1_iv = mp.iv.mpf(u1) * invS + mp.iv.mpf([-eu, eu])
    u2_iv = mp.iv.mpf(u2) * invS + mp.iv.mpf([-eu, eu])
    v1_iv = mp.iv.mpf(v1) * invS + mp.iv.mpf([-ev, ev])
    v2_iv = mp.iv.mpf(v2) * invS + mp.iv.mpf([-ev, ev])
    Frad *= 1.01; zFrad *= 1.01; dGrad *= 1.01
    rF = mp.iv.mpf([-Frad, Frad]); rzF = mp.iv.mpf([-zFrad, zFrad]); rdG = mp.iv.mpf([-dGrad, dGrad])
    Fr = mp.iv.mpf(Fr_i) * invS + rF + cpr + tpr + (u1_iv * cz_iv - u2_iv)
    Fi = mp.iv.mpf(Fi_i) * invS + rF + cpi + tpi + (u1_iv * sz_iv)
    dGr = mp.iv.mpf(dGr_i) * invS + rdG + cpdr
    dGi = mp.iv.mpf(dGi_i) * invS + rdG + cpdi
    nzw_r = mp.iv.mpf("0.5"); nzw_i = -ch_iv / (2 * sh_iv)
    zFr = mp.iv.mpf(zFr_i) * invS + rzF + (nzw_r * dGr - nzw_i * dGi) + (sz1_cb[0] * invS * tpdr - sz1_cb[1] * invS * tpdi) + (v1_iv * cz_iv - v2_iv)
    zFi = mp.iv.mpf(zFi_i) * invS + rzF + (nzw_r * dGi + nzw_i * dGr) + (sz1_cb[0] * invS * tpdi + sz1_cb[1] * invS * tpdr) + (v1_iv * sz_iv)
    sz1r_iv = mp.iv.mpf("0.5"); sz1i_iv = sh_iv / (2 * ch_iv)
    zFr = mp.iv.mpf(zFr_i) * invS + rzF + (nzw_r * dGr - nzw_i * dGi) + (sz1r_iv * tpdr - sz1i_iv * tpdi) + (v1_iv * cz_iv - v2_iv)
    zFi = mp.iv.mpf(zFi_i) * invS + rzF + (nzw_r * dGi + nzw_i * dGr) + (sz1r_iv * tpdi + sz1i_iv * tpdr) + (v1_iv * sz_iv)
    return Fr, Fi, zFr, zFi
  finally:
    mp.iv.dps = old_dps
def verify_adjoint_trough_cap(sig0_iv, actx, pp_last, D_tr=18):
  """Rigorous Taylor-log certification of F_H(e^{i(pi-y)}) and R_adj(pi-y) on y in [0, sig0].
  Here sig0 = 2^-34 ≈ 5.82e-11, min(tpoles) ≈ 7.43e-7 (ratio <= 7.84e-5),
  and the last primal panel covers x in [0, 0.25] => y in [0, 0.495].
  Returns LF(pi - sig0), int_{pi-sig0}^pi LF*rho_0 dy, int_0^{sig0} |R_adj| dy, M_Fr, M_p.
  """
  old_dps = mp.iv.dps
  mp.iv.dps = max(old_dps, 252)
  try:
    D = D_tr
    s0 = mp.iv.mpf(sig0_iv.b)
    s0_pows = [mp.iv.mpf(1)]
    for _ in range(2 * D + 2):
      s0_pows.append((s0_pows[-1] * s0).b)
    def pzero():
      return [mp.iv.mpf(0)] * (D + 1), mp.iv.mpf(0)
    def padd(A, B, cB=1):
      c = [A[0][k] + cB * B[0][k] for k in range(D + 1)]
      r = (A[1] + abs(mp.iv.mpf(cB)).b * B[1]).b
      return c, r
    def pmul(A, B):
      c = [mp.iv.mpf(0)] * (D + 1)
      for i in range(D + 1):
        ai = A[0][i]
        if ai.a == 0 and ai.b == 0: continue
        for j in range(D + 1 - i):
          bj = B[0][j]
          if bj.a == 0 and bj.b == 0: continue
          c[i + j] += ai * bj
      r = mp.iv.mpf(0)
      for i in range(D + 1):
        ai = abs(A[0][i]).b
        if ai == 0: continue
        for j in range(D + 1 - i, D + 1):
          r = (r + ai * abs(B[0][j]).b * s0_pows[i + j]).b
      a_sup = sum((abs(A[0][i]).b * s0_pows[i]).b for i in range(D + 1))
      b_sup = sum((abs(B[0][j]).b * s0_pows[j]).b for j in range(D + 1))
      r = (r + A[1] * b_sup + B[1] * a_sup + A[1] * B[1]).b
      return c, r
    def p_const(v):
      c, r = pzero(); c[0] = v; return c, r
    def p_sin(coeffs_y):
      out = pzero()
      up = p_const(mp.iv.mpf(1))
      fact = 1
      u_sup = sum((abs(coeffs_y[0][k]).b * s0_pows[k]).b for k in range(1, D + 1)) + coeffs_y[1]
      for m in range(1, D + 1):
        fact *= m
        up = pmul(up, coeffs_y)
        if m % 2 == 1:
          sgn = 1 if ((m - 1) // 2) % 2 == 0 else -1
          out = padd(out, up, mp.iv.mpf(sgn) / fact)
      rem = (u_sup ** (D + 1) / math.factorial(D + 1) / (1 - u_sup)).b
      return out[0], (out[1] + rem).b
    def p_cos(coeffs_y):
      out = p_const(mp.iv.mpf(1))
      up = p_const(mp.iv.mpf(1))
      fact = 1
      u_sup = sum((abs(coeffs_y[0][k]).b * s0_pows[k]).b for k in range(1, D + 1)) + coeffs_y[1]
      for m in range(1, D + 1):
        fact *= m
        up = pmul(up, coeffs_y)
        if m % 2 == 0:
          sgn = 1 if (m // 2) % 2 == 0 else -1
          out = padd(out, up, mp.iv.mpf(sgn) / fact)
      rem = (u_sup ** (D + 1) / math.factorial(D + 1) / (1 - u_sup)).b
      return out[0], (out[1] + rem).b
    def p_log1p(u):
      out = pzero()
      up = p_const(mp.iv.mpf(1))
      u_sup = sum((abs(u[0][k]).b * s0_pows[k]).b for k in range(1, D + 1)) + u[1]
      assert float(mp.mpf(u_sup.b)) < 0.1
      for m in range(1, D + 1):
        up = pmul(up, u)
        out = padd(out, up, mp.iv.mpf(1 if m % 2 == 1 else -1) / m)
      rem = (u_sup ** (D + 1) / ((D + 1) * (1 - u_sup))).b
      return out[0], (out[1] + rem).b
    def p_inv1p(u):
      out = p_const(mp.iv.mpf(1))
      up = p_const(mp.iv.mpf(1))
      u_sup = sum((abs(u[0][k]).b * s0_pows[k]).b for k in range(1, D + 1)) + u[1]
      assert float(mp.mpf(u_sup.b)) < 0.5
      for m in range(1, D + 1):
        up = pmul(up, u)
        out = padd(out, up, -1 if m % 2 == 1 else 1)
      rem = (u_sup ** (D + 1) / (1 - u_sup)).b
      return out[0], (out[1] + rem).b
    cy = pzero(); sy = pzero()
    fact = 1
    for k in range(D + 1):
      if k > 0: fact *= k
      if k % 2 == 0:
        cy[0][k] = mp.iv.mpf(1 if (k // 2) % 2 == 0 else -1) / fact
      else:
        sy[0][k] = mp.iv.mpf(1 if ((k - 1) // 2) % 2 == 0 else -1) / fact
    tr_rem = (s0_pows[D + 1] / math.factorial(D + 1) * 2).b
    cy = (cy[0], tr_rem); sy = (sy[0], tr_rem)
    def cmul_p(Ar, Ai, Br, Bi):
      return padd(pmul(Ar, Br), pmul(Ai, Bi), -1), padd(pmul(Ar, Bi), pmul(Ai, Br))
    zr = ([-c for c in cy[0]], cy[1]); zi = sy
    z1r = padd(p_const(mp.iv.mpf(1)), cy, -1); z1i = sy
    wr = padd(p_const(mp.iv.mpf(1)), cy, 1); wi = ([-c for c in sy[0]], sy[1])
    us = pzero()
    for m in range(1, D // 2 + 1):
      deg = 2 * m
      us[0][deg] = mp.iv.mpf((-1) ** m) / (math.factorial(deg + 1) * (1 << deg))
    us = (us[0], (2 * (s0 / 2) ** (D + 2) / math.factorial(D + 3)).b)
    lz1r_sm = p_log1p(us)  # smooth part of ln(2 sin(y/2)) - ln(y)!
    lz1i = pzero(); lz1i[0][0] = mp.iv.pi / 2; lz1i[0][1] = mp.iv.mpf("-0.5")
    ta = actx["ta_iv"]; M0 = actx["M0"]
    Gmr = p_const(ta[M0]); Gmi = pzero()
    dGmr = pzero(); dGmi = pzero()
    for m in range(M0 - 1, -1, -1):
      dGmr, dGmi = cmul_p(dGmr, dGmi, z1r, z1i)
      dGmr = padd(dGmr, Gmr); dGmi = padd(dGmi, Gmi)
      Gmr, Gmi = cmul_p(Gmr, Gmi, z1r, z1i)
      Gmr = padd(Gmr, p_const(ta[m]))
    Fr_ln, Fi_ln = Gmr, Gmi
    Fr_sm = padd(p_const(actx["adj_c0_iv"]), padd(pmul(Gmr, lz1r_sm), pmul(Gmi, lz1i), -1))
    Fi_sm = padd(pmul(Gmr, lz1i), pmul(Gmi, lz1r_sm))
    z_dGr, z_dGi = cmul_p(zr, zi, dGmr, dGmi)
    zFr_ln, zFi_ln = z_dGr, z_dGi
    zFr_sm = padd(pmul(z_dGr, lz1r_sm), pmul(z_dGi, lz1i), -1)
    zFi_sm = padd(pmul(z_dGr, lz1i), pmul(z_dGi, lz1r_sm))
    A_b = [Fraction(0)] * (D + 5); B_fr = []
    for m in range(D + 5):
      A_b[m] = Fraction(1, m + 1)
      for j in range(m, 0, -1): A_b[j - 1] = j * (A_b[j - 1] - A_b[j])
      B_fr.append(A_b[0])
    yc2 = p_const(mp.iv.mpf(1))
    for m in range(1, D // 2 + 1):
      deg = 2 * m
      bf = abs(B_fr[deg]) / math.factorial(deg)
      yc2[0][deg] = -(mp.iv.mpf(bf.numerator) / mp.iv.mpf(bf.denominator))
    q_y = (s0 / (2 * mp.iv.pi.a)).b
    yc2 = (yc2[0], (3 * (q_y ** (2 * (D // 2 + 1))) / (1 - q_y * q_y)).b)
    Gmi_oy = (Gmi[0][1:] + [mp.iv.mpf(0)], (Gmi[1] / sig0_iv.a).b)
    assert Gmi[0][0].a == 0 and Gmi[0][0].b == 0
    zFr_sm = padd(zFr_sm, padd(Gmr, pmul(yc2, Gmi_oy), -2), mp.iv.mpf("0.5"))
    def c_cpow_y(beta_r, beta_i):
      ur = ([c / 2 for c in padd(cy, p_const(mp.iv.mpf(-1)))[0]], cy[1] / 2)
      ui = ([-c / 2 for c in sy[0]], sy[1] / 2)
      Dp = min(D, 8)
      def tr(p):
        rem = p[1]
        for k in range(Dp + 1, D + 1): rem = (rem + abs(p[0][k]).b * s0_pows[k]).b
        return p[0][:Dp + 1] + [mp.iv.mpf(0)] * (D - Dp), rem
      ur = tr(ur); ui = tr(ui)
      u_sup = (sum((abs(ur[0][k]).b * s0_pows[k]).b for k in range(Dp + 1)) +
          sum((abs(ui[0][k]).b * s0_pows[k]).b for k in range(Dp + 1)) + ur[1] + ui[1]).b
      sr = p_const(mp.iv.mpf(1)); si = pzero()
      pr = p_const(mp.iv.mpf(1)); pi_ = pzero()
      bcr = mp.iv.mpf(1); bci = mp.iv.mpf(0)
      bm = (abs(beta_r).b + abs(beta_i).b).b
      for m in range(1, Dp + 1):
        pr, pi_ = cmul_p(pr, pi_, ur, ui)
        fr = (beta_r - (m - 1)) / m; fi = beta_i / m
        bcr, bci = bcr * fr - bci * fi, bcr * fi + bci * fr
        sr = padd(sr, padd(pmul(pr, p_const(bcr)), pmul(pi_, p_const(bci)), -1))
        si = padd(si, padd(pmul(pr, p_const(bci)), pmul(pi_, p_const(bcr))))
      coef_rem = mp.iv.mpf(1)
      for k in range(Dp + 1): coef_rem = (coef_rem * (bm + k) / (k + 1)).b
      rem = (coef_rem * (u_sup ** (Dp + 1)) / (1 - u_sup)).b
      p2 = mp.iv.exp(beta_r * mp.iv.log(2))
      a2 = beta_i * mp.iv.log(2)
      mr = p2 * mp.iv.cos(a2); mi = p2 * mp.iv.sin(a2)
      sr = (sr[0], (sr[1] + rem).b); si = (si[0], (si[1] + rem).b)
      return cmul_p(sr, si, p_const(mr), p_const(mi))
    cy2 = padd(p_const(mp.iv.mpf(1)), cy, 1)  # 1 + cos y = 2 + ...
    u_w = ([c / 2 for c in padd(cy, p_const(mp.iv.mpf(-1)))[0]], cy[1] / 2)
    inv_cy2 = p_inv1p(u_w)  # 2 / (1 + cos y)
    nzw_r = p_const(mp.iv.mpf("0.5"))
    nzw_i = pmul(sy, inv_cy2)
    nzw_i = ([-c / 4 for c in nzw_i[0]], nzw_i[1] / 4)
    dGr = pzero(); dGi = pzero()
    omg = actx["omg_iv"]
    ca_osc = actx["ca_osc_iv"]
    for idx, (_, _, _, _, a_iv) in enumerate(actx["osc_exps"]):
      pr, pi_ = c_cpow_y(a_iv, omg)
      mr, mi = c_cpow_y(a_iv, -omg)
      bcr = padd(pr, mr); bcr = ([c / 2 for c in bcr[0]], bcr[1] / 2)
      bci = padd(pi_, mi); bci = ([c / 2 for c in bci[0]], bci[1] / 2)
      bsr = padd(pi_, mi, -1); bsr = ([c / 2 for c in bsr[0]], bsr[1] / 2)
      bsi = padd(mr, pr, -1); bsi = ([c / 2 for c in bsi[0]], bsi[1] / 2)
      cc = ca_osc[2 * idx]; cs = ca_osc[2 * idx + 1]
      Fr_sm = padd(Fr_sm, padd(pmul(p_const(cc), bcr), pmul(p_const(cs), bsr)))
      Fi_sm = padd(Fi_sm, padd(pmul(p_const(cc), bci), pmul(p_const(cs), bsi)))
      npr = padd(pmul(p_const(a_iv), pr), pmul(p_const(omg), pi_), -1)
      npi = padd(pmul(p_const(a_iv), pi_), pmul(p_const(omg), pr))
      nmr = padd(pmul(p_const(a_iv), mr), pmul(p_const(omg), mi))
      nmi = padd(pmul(p_const(a_iv), mi), pmul(p_const(omg), mr), -1)
      dbcr = padd(npr, nmr); dbcr = ([c / 2 for c in dbcr[0]], dbcr[1] / 2)
      dbci = padd(npi, nmi); dbci = ([c / 2 for c in dbci[0]], dbci[1] / 2)
      dbsr = padd(npi, nmi, -1); dbsr = ([c / 2 for c in dbsr[0]], dbsr[1] / 2)
      dbsi = padd(nmr, npr, -1); dbsi = ([c / 2 for c in dbsi[0]], dbsi[1] / 2)
      dGr = padd(dGr, padd(pmul(p_const(cc), dbcr), pmul(p_const(cs), dbsr)))
      dGi = padd(dGi, padd(pmul(p_const(cc), dbci), pmul(p_const(cs), dbsi)))
    for idx, (_, _, _, _, a_iv) in enumerate(actx["real_exps"]):
      ar, ai = c_cpow_y(a_iv, mp.iv.mpf(0))
      cj = actx["ca_real_iv"][idx]
      Fr_sm = padd(Fr_sm, ar, cj); Fi_sm = padd(Fi_sm, ai, cj)
      dGr = padd(dGr, ar, cj * a_iv); dGi = padd(dGi, ai, cj * a_iv)
    dw_r = padd(cy, p_const(mp.iv.mpf(-1)))
    dw_i = ([-c for c in sy[0]], sy[1])
    dw_sup = (sum((abs(dw_r[0][k]).b * s0_pows[k]).b for k in range(D + 1)) +
         sum((abs(dw_i[0][k]).b * s0_pows[k]).b for k in range(D + 1)) + dw_r[1] + dw_i[1]).b
    Dp = 8
    dw_pr = [p_const(mp.iv.mpf(1))]; dw_pi = [pzero()]
    for m in range(1, Dp + 1):
      nr, ni = cmul_p(dw_pr[-1], dw_pi[-1], dw_r, dw_i)
      dw_pr.append(nr); dw_pi.append(ni)
    cp_c = [mp.iv.mpf(0)] * (Dp + 1); cp_sc = [mp.iv.mpf(0)] * (Dp + 1)
    cp_rem_F = mp.iv.mpf(0); cp_rem_d = mp.iv.mpf(0)
    for cj, tj in zip(actx["ca_cp_iv"], actx["cpoles_iv"]):
      i2pt = 1 / (2 + tj)
      tm = cj * i2pt; td = cj * tj * i2pt * i2pt
      for m in range(Dp + 1):
        cp_c[m] += tm; cp_sc[m] += (m + 1) * td
        tm = -tm * i2pt; td = -td * i2pt
      q_r = (dw_sup * i2pt.b).b
      i1q = (1 / (1 - q_r)).b; acj = abs(cj).b
      cp_rem_F = (cp_rem_F + acj * 3 * (q_r ** (Dp + 1)) * i1q).b
      cp_rem_d = (cp_rem_d + acj * 3 * (q_r ** (Dp + 1)) * ((Dp + 2) * i1q + q_r * i1q * i1q)).b
    csum_r = pzero(); csum_i = pzero(); cdsum_r = pzero(); cdsum_i = pzero()
    for m in range(Dp + 1):
      csum_r = padd(csum_r, dw_pr[m], cp_c[m]); csum_i = padd(csum_i, dw_pi[m], cp_c[m])
      cdsum_r = padd(cdsum_r, dw_pr[m], cp_sc[m]); cdsum_i = padd(cdsum_i, dw_pi[m], cp_sc[m])
    cpr, cpi = cmul_p(wr, wi, csum_r, csum_i)
    cpdr, cpdi = cmul_p(wr, wi, cdsum_r, cdsum_i)
    Fr_sm = padd(Fr_sm, (cpr[0], (cpr[1] + cp_rem_F).b))
    Fi_sm = padd(Fi_sm, (cpi[0], (cpi[1] + cp_rem_F).b))
    dGr = padd(dGr, (cpdr[0], (cpdr[1] + cp_rem_d).b))
    dGi = padd(dGi, (cpdi[0], (cpdi[1] + cp_rem_d).b))
    nz_dGr, nz_dGi = cmul_p(nzw_r, nzw_i, dGr, dGi)
    zFr_sm = padd(zFr_sm, nz_dGr)
    z1_sup = (sum((abs(z1r[0][k]).b * s0_pows[k]).b for k in range(D + 1)) +
         sum((abs(z1i[0][k]).b * s0_pows[k]).b for k in range(D + 1)) + z1r[1] + z1i[1]).b
    z1_pr = [p_const(mp.iv.mpf(1))]; z1_pi = [pzero()]
    for m in range(1, D + 1):
      nr, ni = cmul_p(z1_pr[-1], z1_pi[-1], z1r, z1i)
      z1_pr.append(nr); z1_pi.append(ni)
    tp_c = [mp.iv.mpf(0)] * (D + 1)
    tp_dc = [mp.iv.mpf(0)] * (D + 1)
    tp_rem_F = mp.iv.mpf(0); tp_rem_d = mp.iv.mpf(0)
    for cj, tj in zip(actx["ca_tp_iv"], actx["tpoles_iv"]):
      it = 1 / tj; term = cj * it
      for m in range(1, D + 1):
        tp_c[m] += term
        tp_dc[m] += m * term
        term = -term * it
      q = (z1_sup / tj.a).b
      assert float(mp.mpf(q.b)) < 0.01
      i1q = (1 / (1 - q)).b
      acj = abs(cj).b
      tp_rem_F = (tp_rem_F + acj * (q ** (D + 1)) * i1q).b
      tp_rem_d = (tp_rem_d + acj * (q ** (D + 1)) * ((D + 1) * i1q + q * i1q * i1q)).b
    tpr = pzero(); tpi = pzero(); tpdr = pzero(); tpdi = pzero()
    for m in range(1, D + 1):
      tpr = padd(tpr, z1_pr[m], tp_c[m]); tpi = padd(tpi, z1_pi[m], tp_c[m])
      tpdr = padd(tpdr, z1_pr[m], tp_dc[m]); tpdi = padd(tpdi, z1_pi[m], tp_dc[m])
    tpr = (tpr[0], (tpr[1] + tp_rem_F).b); tpi = (tpi[0], (tpi[1] + tp_rem_F).b)
    tpdr = (tpdr[0], (tpdr[1] + tp_rem_d).b); tpdi = (tpdi[0], (tpdi[1] + tp_rem_d).b)
    Fr_sm = padd(Fr_sm, tpr); Fi_sm = padd(Fi_sm, tpi)
    assert tpdi[0][0].a == 0 and tpdi[0][0].b == 0
    tpdi_oy = (tpdi[0][1:] + [mp.iv.mpf(0)], (tpdi[1] / sig0_iv.a).b)
    zFr_sm = padd(zFr_sm, padd(tpdr, pmul(yc2, tpdi_oy), -2), mp.iv.mpf("0.5"))
    fc_r = [mp.iv.mpf(0)] * (D + 1); fc_i = [mp.iv.mpf(0)] * (D + 1)
    fzc_r = [mp.iv.mpf(0)] * (D + 1)
    frem_F = mp.iv.mpf(0); frem_zF = mp.iv.mpf(0)
    ca_four = actx["ca_four_iv"]
    for k in range(1, actx["D_A"] + 1):
      ck = ca_four[k] * (-1 if k % 2 == 1 else 1)
      kp = mp.iv.mpf(1)
      for m in range(D + 1):
        if m > 0: kp = kp * k / m
        if m % 2 == 0:
          s_ = 1 if (m // 2) % 2 == 0 else -1
          fc_r[m] += ck * kp * s_
          fzc_r[m] += k * ck * kp * s_
        else:
          s_ = -1 if ((m - 1) // 2) % 2 == 0 else 1
          fc_i[m] += ck * kp * s_
      ac = abs(ca_four[k]).b
      tail = (ac * ((k * s0) ** (D + 1)) / math.factorial(D + 1) * 2).b
      frem_F = (frem_F + tail).b
      frem_zF = (frem_zF + k * tail).b
    Fr_sm = padd(Fr_sm, (fc_r, frem_F)); Fi_sm = padd(Fi_sm, (fc_i, frem_F))
    zFr_sm = padd(zFr_sm, (fzc_r, frem_zF))
    ln_s0 = mp.iv.log(sig0_iv)
    int_Fr = mp.iv.mpf(0)
    for k in range(D + 1):
      sk1 = sig0_iv ** (k + 1)
      int_Fr += Fr_ln[0][k] * sk1 * (ln_s0 / (k + 1) - mp.iv.mpf(1) / ((k + 1) ** 2))
      int_Fr += Fr_sm[0][k] * sk1 / (k + 1)
    int_Fr_rem = (Fr_ln[1] * sig0_iv * max(abs(ln_s0 - 1).b, 1) + Fr_sm[1] * sig0_iv).b
    LF_at_sig0 = -(int_Fr + mp.iv.mpf([-int_Fr_rem, int_Fr_rem]))
    d_rho = pp_last["d_rho"]
    xc = pp_last["xc_iv"]; hx = pp_last["hx_iv"]
    rho_c = [mp.iv.mpf(0)] * 7
    du_max = (sig0_iv / (2 * hx) * mp.iv.mpf("1.001")).b
    n_pr = len(d_rho)
    rho_u_der = [mp.iv.mpf(0)] * 10
    for k in range(n_pr):
      dk = d_rho[0] / 2 if k == 0 else d_rho[k]
      Tk = mp.iv.mpf(1)
      for m in range(10):
        if m > 0:
          Tk = Tk * (k * k - (m - 1) * (m - 1)) / (2 * m - 1)
        rho_u_der[m] += dk * Tk
    rho_u_9_sup = mp.iv.mpf(0)
    for k in range(9, n_pr):
      Tk = mp.iv.mpf(1)
      for m in range(1, 10): Tk = Tk * (k * k - (m - 1) * (m - 1)) / (2 * m - 1)
      rho_u_9_sup = (rho_u_9_sup + abs(d_rho[k]).b * Tk).b
    def y_mul(a, b, deg=9):
      out = [mp.iv.mpf(0)] * (deg + 1)
      for i in range(deg + 1):
        for j in range(deg + 1 - i):
          out[i + j] += a[i] * b[j]
      return out
    du_poly = [mp.iv.mpf(0)] * 10
    du_poly[1] = -1 / (2 * hx)
    du_poly[3] = -1 / (48 * hx)
    du_poly[5] = -1 / (768 * hx)
    du_poly[7] = -mp.iv.mpf(61) / (645120 * hx)
    du_rem = (s0_pows[9] / (100000 * hx)).b
    rho_y = [mp.iv.mpf(0)] * 10
    dp = [mp.iv.mpf(0)] * 10; dp[0] = mp.iv.mpf(1)
    fact = 1
    for m in range(9):
      if m > 0:
        fact *= m
        dp = y_mul(dp, du_poly, 9)
      cf = rho_u_der[m] / fact
      for k in range(10):
        rho_y[k] += cf * dp[k]
    rho_u1_max = mp.iv.mpf(0); fm = 1
    for m in range(1, 9):
      if m > 1: fm *= (m - 1)
      rho_u1_max = (rho_u1_max + abs(rho_u_der[m]).b * (du_max ** (m - 1)) / fm).b
    rho_y_rem = (pp_last["E_rho_real"] + rho_u_9_sup * (du_max ** 9) / math.factorial(9) +
          rho_u1_max * du_rem).b
    LF_ln_c = [-Fr_ln[0][k] / (k + 1) for k in range(D + 1)]
    LF_sm_c = [-(Fr_sm[0][k] / (k + 1) - Fr_ln[0][k] / ((k + 1) ** 2)) for k in range(D + 1)]
    int_LR = mp.iv.mpf(0)
    for j in range(10):
      for k in range(min(D + 1, 10)):
        p = j + k + 2
        sp = sig0_iv ** p
        int_LR += rho_y[j] * LF_ln_c[k] * sp * (ln_s0 / p - mp.iv.mpf(1) / (p * p))
        int_LR += rho_y[j] * LF_sm_c[k] * sp / p
    LF_sup = (sum((abs(LF_ln_c[k]).b * (abs(ln_s0).b + 1) + abs(LF_sm_c[k]).b) * s0_pows[k] for k in range(D + 1)) + int_Fr_rem / sig0_iv.a).b * sig0_iv
    rho_sup_t = (sum((abs(rho_y[j]).b * s0_pows[j]).b for j in range(10)) + rho_y_rem).b
    rem_k10 = sum((abs(LF_ln_c[k]).b * (abs(ln_s0).b + 1) + abs(LF_sm_c[k]).b) * s0_pows[k + 1] for k in range(10, D + 1))
    int_LR_rem = (sig0_iv * (rho_y_rem * LF_sup + rho_sup_t * (rem_k10 + int_Fr_rem))).b
    int_LR += mp.iv.mpf([-int_LR_rem, int_LR_rem])
    th_u_der = [mp.iv.mpf(0)] * 7
    for k in range(n_pr):
      dk = pp_last["d_th"][0] / 2 if k == 0 else pp_last["d_th"][k]
      Tk = mp.iv.mpf(1)
      for m in range(7):
        if m > 0: Tk = Tk * (k * k - (m - 1) * (m - 1)) / (2 * m - 1)
        th_u_der[m] += dk * Tk
    I_pi = pp_last["I_cur"]
    G_I = pp_last["G_I"]
    I_pi += G_I[0] / 2
    for k in range(1, len(G_I)): I_pi += G_I[k]
    I_pi += mp.iv.mpf([-pp_last["E_I_real"], pp_last["E_I_real"]])
    th_y = [mp.iv.mpf(0)] * 7
    dp = [mp.iv.mpf(0)] * 7; dp[0] = mp.iv.mpf(1); fact = 1
    for m in range(6):
      if m > 0: fact *= m; dp = y_mul(dp, du_poly, 6)
      cf = th_u_der[m] / fact
      for k in range(7): th_y[k] += cf * dp[k]
    th_u6 = sum((abs(pp_last["d_th"][k]).b * (k ** 12)).b for k in range(6, n_pr))
    th_u1_max = mp.iv.mpf(0); fm = 1
    for m in range(1, 6):
      if m > 1: fm *= (m - 1)
      th_u1_max = (th_u1_max + abs(th_u_der[m]).b * (du_max ** (m - 1)) / fm).b
    th_rem = (pp_last["E_th_real"] + th_u6 * (du_max ** 6) / 720 + th_u1_max * du_rem).b
    th_y_p = (th_y, th_rem)
    th_p = (th_y + [mp.iv.mpf(0)] * (D - 6), th_rem)
    thp_p = ([-((k + 1) * th_y[k + 1]) for k in range(6)] + [mp.iv.mpf(0)] * (D - 5),
        (th_u6 * (du_max ** 5) / (120 * 2 * hx.a) + pp_last["E_dth_real"] / (2 * hx.a)).b)
    def t6_rem(arr):
      return sum((abs(arr[0][k]).b * s0_pows[k]).b for k in range(7, D + 1)) + arr[1]
    c_th = ([mp.iv.mpf(1)] + [mp.iv.mpf(0)] * D, (th_rem + t6_rem(th_p) + s0_pows[2] * 0.5).b)
    th_p0 = ([mp.iv.mpf(0)] + th_p[0][1:], (th_p[1] + abs(th_p[0][0]).b).b)
    cos_th = p_cos(th_p0); sin_th = p_sin(th_p0)
    ct_m1 = padd(cos_th, p_const(mp.iv.mpf(-1)))
    sec_th = p_inv1p(ct_m1); sec2_th = pmul(sec_th, sec_th)
    I_p = p_const(I_pi)
    for k in range(6):
      I_p[0][k + 1] = -sin_th[0][k] / (k + 1)
    I_p = (I_p[0], (sin_th[1] * sig0_iv + sum((abs(sin_th[0][k]).b * s0_pows[k + 1]).b for k in range(6, D + 1))).b)
    R_ln = padd(p_const(mp.iv.mpf(0)), Fr_ln, mp.iv.mpf(1) / 3)
    R_ln = padd(R_ln, pmul(pmul(I_p, zFr_ln), sec_th), -1)
    R_ln = padd(R_ln, pmul(pmul(I_p, Fi_ln), pmul(sin_th, pmul(thp_p, sec2_th))), -1)
    R_sm = padd(p_const(mp.iv.mpf(1) / (3 * mp.iv.pi)), Fr_sm, mp.iv.mpf(1) / 3)
    R_sm = padd(R_sm, pmul(pmul(I_p, zFr_sm), sec_th), -1)
    R_sm = padd(R_sm, pmul(pmul(I_p, Fi_sm), pmul(sin_th, pmul(thp_p, sec2_th))), -1)
    adj_err_trough = mp.iv.mpf(0)
    for k in range(D + 1):
      sk1 = s0_pows[k + 1]
      adj_err_trough = (adj_err_trough + abs(R_ln[0][k]).b * sk1 * (abs(ln_s0).b / (k + 1) + mp.iv.mpf(1) / ((k + 1) ** 2))).b
      adj_err_trough = (adj_err_trough + abs(R_sm[0][k]).b * sk1 / (k + 1)).b
    adj_err_trough = (adj_err_trough + (R_ln[1] * (abs(ln_s0).b + 1) + R_sm[1]) * sig0_iv.b).b
    M_Fr_tr = (sum((abs(Fr_ln[0][k]).b * s0_pows[k]).b for k in range(D + 1)) * (abs(ln_s0).b + 1) +
         sum((abs(Fr_sm[0][k]).b * s0_pows[k]).b for k in range(D + 1)) + Fr_ln[1] * (abs(ln_s0).b + 1) + Fr_sm[1]).b
    th_sup_tr = (sum((abs(th_p0[0][k]).b * s0_pows[k]).b for k in range(D + 1)) + th_p0[1]).b
    cos_tr_lo = mp.iv.cos(th_sup_tr).a
    assert cos_tr_lo > mp.iv.mpf("0.5")
    M_p_tr = ((sum((abs(Fi_ln[0][k]).b * s0_pows[k]).b for k in range(D + 1)) * (abs(ln_s0).b + 1) +
         sum((abs(Fi_sm[0][k]).b * s0_pows[k]).b for k in range(D + 1)) + Fi_ln[1] * (abs(ln_s0).b + 1) + Fi_sm[1]) / cos_tr_lo).b
    return {
      "LF_sig0": LF_at_sig0,
      "int_LF_rho_trough": int_LR,
      "adj_err_trough": adj_err_trough,
      "M_Fr_trough": M_Fr_tr,
      "M_p_trough": M_p_tr,
    }
  finally:
    mp.iv.dps = old_dps

def int_ball_to_iv(m,rad,invS_iv):
  r_iv=mp.iv.mpf(rad)
  return mp.iv.mpf(m)*invS_iv+mp.iv.mpf([-r_iv.b,r_iv.b])

def _unpack_raw(raw):
  out=[]; i=0; n=len(raw)
  while i<n:
    ln=raw[i]; i+=1
    out.append(int.from_bytes(raw[i:i+ln],"big",signed=True) if ln else 0); i+=ln
  return out

def _make_dyadic_poles(P,S_int,tn,ts):
  sqP=math.isqrt(P<<32); out=[]
  for j in range(P,0,-1):
    ef=(S_int*(sqP-math.isqrt(j<<32)))>>16; q=ef>>16; r=ef&65535
    out.append(((tn*(((3<<16)-r)<<28))//((3<<16)+r),28+ts+q))
  return out

def init_adjoint_ctx(mus_iv):
  mp.mp.dps=DPS_WORK; mp.iv.dps=DPS_WORK
  s3=mp.iv.sqrt(3); hpi=mp.iv.pi/2; w=mp.mpf("0.7143"); tol=mp.mpf(10)**(-(DPS_WORK-12))
  for _ in range(60):
    a=(mp.pi/2)*w; t=mp.tanh(a); f=mp.sqrt(3)*w*t-1
    df=mp.sqrt(3)*(t+w*(mp.pi/2)/(mp.cosh(a)**2)); dw=f/df; w-=dw
    if abs(dw)<tol: break
  h=mp.mpf(10)**(-(DPS_WORK-14)); wl,wh=w-h,w+h
  def _th(x):
    e=mp.iv.exp(x); ie=1/e; return (e-ie)/(e+ie)
  fl=s3*wl*_th(hpi*wl)-1; fh=s3*wh*_th(hpi*wh)-1
  assert (fl.b<0 and fh.a>0) or (fl.a>0 and fh.b<0)
  omg_iv=mp.iv.mpf([wl,wh])
  ca_raw=_unpack_raw(zlib.decompress(base64.b85decode("".join(CA_ZB85.split()).encode("ascii"))))
  ta_raw=_unpack_raw(base64.b85decode("".join(TA_B85.split()).encode("ascii")))
  cpoles=_make_dyadic_poles(P_C,S_C,TMAX_C[0],TMAX_C[1])
  tpoles=_make_dyadic_poles(P_T,S_T,TMAX_T[0],TMAX_T[1])
  sc_ca=mp.iv.mpf(1)/(1<<Q_CA); sc_ta=mp.iv.mpf(1)/(1<<Q_TA)
  ta_iv=[mp.iv.mpf(v)*sc_ta for v in ta_raw]
  no=len(ALPHAS_OSC); nr=len(ALPHAS_REAL)
  ca_osc=[mp.iv.mpf(v)*sc_ca for v in ca_raw[:2*no]]; i1=2*no
  ca_real=[mp.iv.mpf(v)*sc_ca for v in ca_raw[i1:i1+nr]]; i2=i1+nr
  ca_cp=[mp.iv.mpf(v)*sc_ca for v in ca_raw[i2:i2+P_C]]; i3=i2+P_C
  ca_tp=[mp.iv.mpf(v)*sc_ca for v in ca_raw[i3:i3+P_T]]
  ca_four=[mp.iv.mpf(0)]+[mp.iv.mpf(v)*sc_ca for v in ca_raw[i3+P_T:]]
  cp_iv=[mp.iv.mpf(m)/(1<<sh) for m,sh in cpoles]
  tp_iv=[mp.iv.mpf(m)/(1<<sh) for m,sh in tpoles]
  c0=mp.iv.mpf(0)
  for j in range(no): c0-=ca_osc[2*j]
  for j in range(nr): c0-=ca_real[j]
  for j in range(P_C): c0-=ca_cp[j]/(1+cp_iv[j])
  for j in range(P_T): c0-=ca_tp[j]/(1+tp_iv[j])
  osc_exps=[(n0,n1,n2,n3,n0+n1*mus_iv[0]+n2*mus_iv[1]+n3*mus_iv[2]) for n0,n1,n2,n3 in ALPHAS_OSC]
  real_exps=[(n0,n1,n2,n3,n0+n1*mus_iv[0]+n2*mus_iv[1]+n3*mus_iv[2]) for n0,n1,n2,n3 in ALPHAS_REAL]
  max_n=[max([e[k] for e in ALPHAS_OSC]+[e[k] for e in ALPHAS_REAL]) for k in range(4)]
  S=1<<B_ADJ; invS=mp.iv.mpf(1)/S
  actx={
    "B":B_ADJ,"S":S,"invS":invS,"mus_iv":mus_iv[:3],"omg_iv":omg_iv,"M0":M0,"D_A":D_A,
    "ta_iv":ta_iv,"adj_c0_iv":c0,"ca_osc_iv":ca_osc,"ca_real_iv":ca_real,
    "ca_cp_iv":ca_cp,"ca_tp_iv":ca_tp,"ca_four_iv":ca_four,"cpoles_iv":cp_iv,"tpoles_iv":tp_iv,
    "osc_exps":osc_exps,"real_exps":real_exps,"max_n":max_n,"cpoles":cpoles,"tpoles":tpoles,
  }
  init_fast_adj_ctx(actx)
  return actx

def prep_int_cheb(d_arr,B,S,invS_f):
  ms=[]; rs=[]; C=0.0; ec=0.0
  for k,x in enumerate(d_arr):
    m,r=fast_iv_to_ball(x/2 if k==0 else x,B,S,invS_f)
    ms.append(m); rs.append(r)
    ab=abs(float(m))/S+r; wt=k if k>0 else 1
    C+=ab*wt; ec+=r*wt
  return (ms,C,ec)

def prep_deriv_cheb(d_arr,B,S,invS_f):
  n=len(d_arr); c=[mp.iv.mpf(0)]*max(1,n-1)
  for k in range(n-2,-1,-1):
    c[k]=(c[k+2] if (k+2)<(n-1) else mp.iv.mpf(0))+2*(k+1)*d_arr[k+1]
  return prep_int_cheb(c,B,S,invS_f)

def eval_int_cheb(prep,uB,uR,B,S,invS_iv,invS_f,E_real):
  ms,C,ec=prep; n=len(ms); tu=2*uB; b1=b2=0
  for k in range(n-1,0,-1): b0=((tu*b1)>>B)-b2+ms[k]; b2=b1; b1=b0
  val=((uB*b1)>>B)-b2+ms[0]
  err=(ec+uR*C*n*0.5+n*n*invS_f)*1.02
  return mp.iv.mpf(val)*invS_iv+mp.iv.mpf([-err,err])+mp.iv.mpf([-E_real.b,E_real.b])

def cheb_sup_iv(d_arr,E_real):
  s=(abs(d_arr[0]/2).b+E_real).b
  for k in range(1,len(d_arr)): s=(s+abs(d_arr[k]).b).b
  return s

def cheb_inner_product_iv(d_f,E_f,f_sup,d_g,E_g,g_sup):
  nf=len(d_f); ng=len(d_g); mm=nf+ng
  Im=[mp.iv.mpf(0)]*(mm+1)
  for m in range(0,mm+1,2): Im[m]=mp.iv.mpf(2)/(1-m*m)
  f0=[d_f[k]/2 if k==0 else d_f[k] for k in range(nf)]
  g0=[d_g[j]/2 if j==0 else d_g[j] for j in range(ng)]
  tot=mp.iv.mpf(0)
  for par in (0,1):
    for k in range(par,nf,2):
      fk=f0[k]; sa=mp.iv.mpf(0)
      for j in range(par,ng,2): sa+=g0[j]*(Im[k+j]+Im[abs(k-j)])
      tot+=fk*sa/2
  err=(2*E_f*g_sup+2*(f_sup+E_f)*E_g).b
  return tot+mp.iv.mpf([-err,err])

def _bound_F_from_geom(w_lo,w_hi,z1_lo,z1_hi,ev_hi,dw_fn,dz_fn,actx):
  omg=actx["omg_hi"]; ep_o=math.exp(math.pi*omg)
  ln_z1=max(abs(math.log(z1_lo)),abs(math.log(z1_hi)))+math.pi
  Gm=dGm=0.0; rp=1.0
  for k,ta_a in enumerate(actx["ta_abs"]):
    Gm+=ta_a*rp
    if k>=1: dGm+=k*ta_a*(rp/z1_hi)
    rp*=z1_hi
  MF=actx["c0_abs"]+Gm*ln_z1; MdG=0.0; MzF=ev_hi*(dGm*ln_z1+Gm/z1_lo)
  for alo,ahi,acc,acs in actx["osc_ell"]:
    wa=max(w_lo**alo,w_lo**ahi,w_hi**alo,w_hi**ahi); mg=(acc+acs)*wa*ep_o
    MF+=mg; MdG+=mg*(ahi+omg)
  for alo,ahi,ac in actx["real_ell"]:
    wa=max(w_lo**alo,w_lo**ahi,w_hi**alo,w_hi**ahi); mg=ac*wa
    MF+=mg; MdG+=mg*ahi
  for ac,tl,th in actx["cp_ell"]:
    dl=dw_fn(tl); assert dl>0; q=w_hi/dl; MF+=ac*q; MdG+=ac*q*(th/dl)
  MzF+=(ev_hi/w_lo)*MdG
  Mtpd=0.0
  for ac,tl,th in actx["tp_ell"]:
    dl=dz_fn(tl); assert dl>0; q=z1_hi/dl; MF+=ac*q; Mtpd+=ac*q*(th/dl)
  MzF+=(ev_hi/z1_lo)*Mtpd
  ep=1.0
  for k in range(1,actx["D_A"]+1):
    ep*=ev_hi; ac=actx["four_abs"][k]
    if ac: MF+=ac*ep; MzF+=k*ac*ep
  return mp.iv.mpf(MF*1.03),mp.iv.mpf(MzF*1.03)

def bound_F_on_x_ellipse_iv(xa,xb,rho,actx):
  old=mp.iv.dps; mp.iv.dps=30
  try:
    xc=(xa+xb)/2; hx=(xb-xa)/2; ar=(rho+1/rho)/2; br=(rho-1/rho)/2
    xmin=xc-ar*hx; xmax=xc+ar*hx; vmax=br*hx
    assert xmin>0.05 and vmax<1.50
    r_lo=math.exp(-xmax); r_hi=math.exp(-xmin)
    # Using tau = exp(-x): |1-i*tau| in [sqrt(1+r^2-2r sin v), 1+r]
    sv=math.sin(vmax); cv=math.cos(vmax)
    d1_lo=math.sqrt(max(1e-30,min(1+r_lo*r_lo-2*r_lo*sv,1+r_hi*r_hi-2*r_hi*sv,cv*cv)))
    d1_hi=1+r_hi
    w_lo=4*r_lo/(d1_hi*d1_hi); w_hi=4*r_hi/(d1_lo*d1_lo)
    z1_lo=2*(1-r_hi*r_hi)/(d1_hi*d1_hi); z1_hi=2*(1+r_hi*r_hi)/(d1_lo*d1_lo)
    # |Im(s)| <= vmax * S_max where S_max = 2 / sqrt(sinh^2(xmin) + cos^2(vmax))
    sh_m=math.sinh(xmin); S_max=2/math.sqrt(sh_m*sh_m+cv*cv); Vt=vmax*S_max
    ev_hi=math.exp(Vt)
    fac=(1-sv)/8.0
    dw_fn=lambda t: fac*(t*(1+r_lo*r_lo)+2*(2+t)*r_lo)
    dz_fn=lambda t: (2+t)*((1-r_hi)**2)/((1+r_hi)**2)
    return _bound_F_from_geom(w_lo,w_hi,z1_lo,z1_hi,ev_hi,dw_fn,dz_fn,actx)
  finally: mp.iv.dps=old

def bound_F_on_sig_ellipse_iv(sa,sb,rho,actx):
  sc=(sa+sb)/2; hs=(sb-sa)/2; ar=(rho+1/rho)/2; br=(rho-1/rho)/2
  x_lo=sc-ar*hs; x_hi=sc+ar*hs; y_max=br*hs
  assert x_lo>0 and x_hi<1.5
  ey_hi=math.exp(y_max); ey_lo=math.exp(-y_max)
  z1_lo=ey_lo*math.sin(x_lo); z1_hi=1+ey_hi
  w_lo=1+ey_lo*math.cos(x_hi); w_hi=1+ey_hi
  dw_fn=lambda t: t+1+ey_lo*math.cos(x_hi)
  dz_fn=lambda t: math.hypot(max(0.0,t+1-ey_hi),ey_lo*math.sin(x_lo))
  return _bound_F_from_geom(w_lo,w_hi,z1_lo,z1_hi,ey_hi,dw_fn,dz_fn,actx)

def verify_adjoint_crest_cap(t_min_iv,actx,pr_cr,A_adj=4.0):
  old=mp.iv.dps; mp.iv.dps=max(old,252)
  try:
    t_hi=mp.iv.mpf(t_min_iv.b); mus=actx["mus_iv"]; omg=actx["omg_iv"]; pi_iv=mp.iv.pi
    inv_tA=mp.iv.exp(-mp.iv.mpf(A_adj)*mp.iv.log(t_hi)).b; A_iv=mp.iv.mpf(A_adj)
    exps=[]
    m1m=int(A_adj/float(mp.mpf(mus[0].a)))+1; m2m=int(A_adj/float(mp.mpf(mus[1].a)))+1; m3m=int(A_adj/float(mp.mpf(mus[2].a)))+1
    for n1 in range(m1m+1):
      for n2 in range(m2m+1):
        for n3 in range(m3m+1):
          v=n1*mus[0]+n2*mus[1]+n3*mus[2]
          if float(mp.mpf(v.a))>A_adj+1e-9: continue
          for n0 in range(int(A_adj)+1):
            a=v+n0
            if float(mp.mpf(a.a))<=A_adj+1e-9: exps.append(((n0,n1,n2,n3),a))
    exps.sort(key=lambda x:float(mp.mpf(x[1].mid)))
    k2i={k:i for i,(k,_) in enumerate(exps)}; av=[a for _,a in exps]; M=len(exps)
    tpow=[mp.iv.mpf(1) if i==0 else mp.iv.exp(av[i]*mp.iv.log(t_hi)).b for i in range(M)]
    tA=mp.iv.exp(A_iv*mp.iv.log(t_hi)).b
    def sz(): return [mp.iv.mpf(0)]*M,mp.iv.mpf(0)
    def sc_(v): c=[mp.iv.mpf(0)]*M; c[0]=v; return c,mp.iv.mpf(0)
    def sad(A,B,cb=1): return [A[0][i]+cb*B[0][i] for i in range(M)],(A[1]+abs(mp.iv.mpf(cb)).b*B[1]).b
    def sml(A,B):
      c=[mp.iv.mpf(0)]*M; r=mp.iv.mpf(0)
      for i in range(M):
        ai=A[0][i]
        if ai.a==0 and ai.b==0: continue
        ki=exps[i][0]; abi=abs(ai).b
        for j in range(M):
          bj=B[0][j]
          if bj.a==0 and bj.b==0: continue
          kj=exps[j][0]; ix=k2i.get((ki[0]+kj[0],ki[1]+kj[1],ki[2]+kj[2],ki[3]+kj[3]))
          if ix is not None: c[ix]+=ai*bj
          else: r=(r+abi*abs(bj).b*mp.iv.exp((av[i]+av[j]-A_iv)*mp.iv.log(t_hi)).b).b
      as_=sum((abs(A[0][i]).b*tpow[i]).b for i in range(M)); bs_=sum((abs(B[0][j]).b*tpow[j]).b for j in range(M))
      return c,(r+A[1]*bs_+B[1]*as_+A[1]*B[1]*tA).b
    def sip(k,v): c,r=sz(); c[k2i[(k,0,0,0)]]=v; return c,r
    def cm(Ar,Ai,Br,Bi): return sad(sml(Ar,Br),sml(Ai,Bi),-1),sad(sml(Ar,Bi),sml(Ai,Br))
    D=int(A_adj); cs_=sz(); sn_=sz(); fc=1
    for k in range(D+1):
      if k>0: fc*=k
      if k%2==0: cs_[0][k2i[(k,0,0,0)]]=mp.iv.mpf((-1)**(k//2))/fc
      else: sn_[0][k2i[(k,0,0,0)]]=mp.iv.mpf((-1)**((k-1)//2))/fc
    trr=(2*(t_hi**(D+1))/math.factorial(D+1)*inv_tA).b; cs_=(cs_[0],trr); sn_=(sn_[0],trr)
    zr,zi=cs_,sn_; wr=sad(sc_(mp.iv.mpf(1)),cs_,-1); wi=([-x for x in sn_[0]],sn_[1])
    z1r=sad(sc_(mp.iv.mpf(1)),cs_,1); z1i=sn_
    uc=sz()
    for m in range(1,D//2+1): d=2*m; uc[0][k2i[(d,0,0,0)]]=mp.iv.mpf((-1)**m)/(math.factorial(d)*(1<<d))
    uc=(uc[0],(2*((t_hi/2)**(D+2))/math.factorial(D+2)*inv_tA).b)
    ucs=(sum((abs(uc[0][i]).b*tpow[i]).b for i in range(M))+uc[1]*tA).b
    lz1r=sc_(mp.iv.log(2)); up=sc_(mp.iv.mpf(1))
    for m in range(1,D//2+1): up=sml(up,uc); lz1r=sad(lz1r,up,mp.iv.mpf(1 if m%2 else -1)/m)
    lz1r=(lz1r[0],(lz1r[1]+(ucs**(D//2+1))/((D//2+1)*(1-ucs))*inv_tA).b); lz1i=sip(1,mp.iv.mpf("0.5"))
    us=sz()
    for m in range(1,D//2+1): d=2*m; us[0][k2i[(d,0,0,0)]]=mp.iv.mpf((-1)**m)/(math.factorial(d+1)*(1<<d))
    us=(us[0],(2*((t_hi/2)**(D+2))/math.factorial(D+3)*inv_tA).b)
    uss=(sum((abs(us[0][i]).b*tpow[i]).b for i in range(M))+us[1]*tA).b
    lsnc=sz(); up=sc_(mp.iv.mpf(1))
    for m in range(1,D//2+1): up=sml(up,us); lsnc=sad(lsnc,up,mp.iv.mpf(1 if m%2 else -1)/m)
    lsnc=(lsnc[0],(lsnc[1]+(uss**(D//2+1))/((D//2+1)*(1-uss))*inv_tA).b)
    def sexp(u):
      o=sc_(mp.iv.mpf(1)); up=sc_(mp.iv.mpf(1)); fc=1
      us_=(sum((abs(u[0][i]).b*tpow[i]).b for i in range(1,M))+u[1]*tA).b
      for m in range(1,D+1): fc*=m; up=sml(up,u); o=sad(o,up,mp.iv.mpf(1)/fc)
      return o[0],(o[1]+(us_**(D+1))/math.factorial(D+1)*mp.iv.exp(us_).b*inv_tA).b
    def scs(u):
      co=sc_(mp.iv.mpf(1)); si=sz(); up=sc_(mp.iv.mpf(1)); fc=1
      us_=(sum((abs(u[0][i]).b*tpow[i]).b for i in range(1,M))+u[1]*tA).b
      for m in range(1,D+1):
        fc*=m; up=sml(up,u)
        if m%2==0: co=sad(co,up,mp.iv.mpf((-1)**(m//2))/fc)
        else: si=sad(si,up,mp.iv.mpf((-1)**((m-1)//2))/fc)
      rm=((us_**(D+1))/math.factorial(D+1)*2*inv_tA).b
      return (co[0],(co[1]+rm).b),(si[0],(si[1]+rm).b)
    def wpr(n0,n1,n2,n3,aiv):
      ms=sexp(sad(sz(),lsnc,aiv)); a0=-aiv*pi_iv/2; c0,s0=mp.iv.cos(a0),mp.iv.sin(a0)
      cd,sd=scs(sip(1,aiv/2)); ca=sad(sad(sz(),cd,c0),sd,-s0); sa=sad(sad(sz(),cd,s0),sd,c0)
      br=sml(ms,ca); bi=sml(ms,sa)
      def sh(S_):
        o=[mp.iv.mpf(0)]*M; rm=S_[1]
        for i in range(M):
          v=S_[0][i]
          if v.a==0 and v.b==0: continue
          ki=exps[i][0]; ix=k2i.get((ki[0]+n0,ki[1]+n1,ki[2]+n2,ki[3]+n3))
          if ix is not None: o[ix]=v
          else: rm=(rm+abs(v).b*mp.iv.exp((av[i]+aiv-A_iv)*mp.iv.log(t_hi)).b).b
        return o,rm
      return sh(br),sh(bi)
    eps=sad(sz(),sexp(sip(1,-omg/2)),mp.iv.exp(omg*pi_iv/2))
    ems=sad(sz(),sexp(sip(1,omg/2)),mp.iv.exp(-omg*pi_iv/2))
    clo,slo=scs(sad(sz(),lsnc,omg))
    epc=sml(eps,clo); epsn=sml(eps,slo); emc=sml(ems,clo); emsn=sml(ems,slo)
    wiw_r=(epc,([-x for x in epsn[0]],epsn[1])); wiw_i=(epsn,epc)
    wmiw_r=(emc,([-x for x in emsn[0]],emsn[1]))
    wmiw_i=(([-x for x in emsn[0]],emsn[1]),([-x for x in emc[0]],emc[1]))
    ta=actx["ta_iv"]; Gmr=sc_(ta[M0]); Gmi=sz(); dGmr=sz(); dGmi=sz()
    for m in range(M0-1,-1,-1):
      dGmr,dGmi=cm(dGmr,dGmi,z1r,z1i); dGmr=sad(dGmr,Gmr); dGmi=sad(dGmi,Gmi)
      Gmr,Gmi=cm(Gmr,Gmi,z1r,z1i); Gmr=sad(Gmr,sc_(ta[m]))
    Fr0=sad(sc_(actx["adj_c0_iv"]),sad(sml(Gmr,lz1r),sml(Gmi,lz1i),-1))
    Fi0=sad(sml(Gmr,lz1i),sml(Gmi,lz1r))
    th_=sz(); th_[0][k2i[(1,0,0,0)]]=mp.iv.mpf("0.5")
    if D>=3: th_[0][k2i[(3,0,0,0)]]=mp.iv.mpf(1)/24
    th_=(th_[0],(2*((t_hi/2)**(D+1))*inv_tA).b)
    sz1r=sc_(mp.iv.mpf("0.5")); sz1i=sad(sz(),th_,mp.iv.mpf("0.5"))
    zdGr,zdGi=cm(zr,zi,dGmr,dGmi)
    zFr0=sad(sad(sml(zdGr,lz1r),sml(zdGi,lz1i),-1),sad(sml(Gmr,sz1r),sml(Gmi,sz1i),-1))
    Ab=[Fraction(0)]*(D+5); Bfr=[]
    for m in range(D+5):
      Ab[m]=Fraction(1,m+1)
      for j in range(m,0,-1): Ab[j-1]=j*(Ab[j-1]-Ab[j])
      Bfr.append(Ab[0])
    sc2=sc_(mp.iv.mpf(1))
    for m in range(1,D//2+1):
      dg=2*m; bf=abs(Bfr[dg])/math.factorial(dg)
      sc2[0][k2i[(dg,0,0,0)]]=-(mp.iv.mpf(bf.numerator)/mp.iv.mpf(bf.denominator))
    qs=(t_hi/(2*mp.iv.pi.a)).b; sc2=(sc2[0],(3*(qs**(2*(D//2+1)))/(1-qs*qs)*inv_tA).b)
    szFr0=sml(zFr0,sip(1,mp.iv.mpf(1))); szFr_c=sz(); szFr_s=sz()
    dGr0=sz(); dGi0=sz(); dGrc=sz(); dGrs=sz(); dGic=sz(); dGis=sz()
    Fr_c=sz(); Fr_s=sz(); Fi_c=sz(); Fi_s=sz()
    ca_osc=actx["ca_osc_iv"]; w_hi=(t_hi*mp.iv.mpf("1.001")).b; ep_o=mp.iv.exp(omg*pi_iv/2).b
    for idx,(n0,n1,n2,n3,aiv) in enumerate(actx["osc_exps"]):
      if float(mp.mpf(aiv.a))>A_adj+1e-9:
        wa=mp.iv.exp(aiv*mp.iv.log(w_hi)).b
        mg=((abs(ca_osc[2*idx]).b+abs(ca_osc[2*idx+1]).b)*wa*ep_o*2*inv_tA).b
        Fr0=(Fr0[0],(Fr0[1]+mg).b); Fi0=(Fi0[0],(Fi0[1]+mg).b)
        dm=(mg*(aiv.b+omg.b)).b; dGr0=(dGr0[0],(dGr0[1]+dm).b); dGi0=(dGi0[0],(dGi0[1]+dm).b); continue
      ar,ai=wpr(n0,n1,n2,n3,aiv); cc=ca_osc[2*idx]; cs=ca_osc[2*idx+1]
      for chi in (0,1):
        pr,pi_=cm(ar,ai,wiw_r[chi],wiw_i[chi]); mr,mi_=cm(ar,ai,wmiw_r[chi],wmiw_i[chi])
        bcr=sad(pr,mr); bcr=([x/2 for x in bcr[0]],bcr[1]/2)
        bci=sad(pi_,mi_); bci=([x/2 for x in bci[0]],bci[1]/2)
        bsr=sad(pi_,mi_,-1); bsr=([x/2 for x in bsr[0]],bsr[1]/2)
        bsi=sad(mr,pr,-1); bsi=([x/2 for x in bsi[0]],bsi[1]/2)
        npr=sad(sad(sz(),pr,aiv),pi_,-omg); npi=sad(sad(sz(),pi_,aiv),pr,omg)
        nmr=sad(sad(sz(),mr,aiv),mi_,omg); nmi=sad(sad(sz(),mi_,aiv),mr,-omg)
        dbcr=sad(npr,nmr); dbcr=([x/2 for x in dbcr[0]],dbcr[1]/2)
        dbci=sad(npi,nmi); dbci=([x/2 for x in dbci[0]],dbci[1]/2)
        dbsr=sad(npi,nmi,-1); dbsr=([x/2 for x in dbsr[0]],dbsr[1]/2)
        dbsi=sad(nmr,npr,-1); dbsi=([x/2 for x in dbsi[0]],dbsi[1]/2)
        if chi==0:
          Fr_c=sad(sad(Fr_c,bcr,cc),bsr,cs); Fi_c=sad(sad(Fi_c,bci,cc),bsi,cs)
          dGrc=sad(sad(dGrc,dbcr,cc),dbsr,cs); dGic=sad(sad(dGic,dbci,cc),dbsi,cs)
        else:
          Fr_s=sad(sad(Fr_s,bcr,cc),bsr,cs); Fi_s=sad(sad(Fi_s,bci,cc),bsi,cs)
          dGrs=sad(sad(dGrs,dbcr,cc),dbsr,cs); dGis=sad(sad(dGis,dbci,cc),dbsi,cs)
    ca_real=actx["ca_real_iv"]
    for idx,(n0,n1,n2,n3,aiv) in enumerate(actx["real_exps"]):
      cj=ca_real[idx]
      if float(mp.mpf(aiv.a))>A_adj+1e-9:
        mg=(abs(cj).b*mp.iv.exp(aiv*mp.iv.log(w_hi)).b*inv_tA).b
        Fr0=(Fr0[0],(Fr0[1]+mg).b); Fi0=(Fi0[0],(Fi0[1]+mg).b)
        dGr0=(dGr0[0],(dGr0[1]+mg*aiv.b).b); dGi0=(dGi0[0],(dGi0[1]+mg*aiv.b).b); continue
      ar,ai=wpr(n0,n1,n2,n3,aiv)
      Fr0=sad(Fr0,ar,cj); Fi0=sad(Fi0,ai,cj); dGr0=sad(dGr0,ar,cj*aiv); dGi0=sad(dGi0,ai,cj*aiv)
    w_pr=[sc_(mp.iv.mpf(1))]; w_pi=[sz()]
    for m in range(1,D+1): nr,ni=cm(w_pr[-1],w_pi[-1],wr,wi); w_pr.append(nr); w_pi.append(ni)
    cpc=[mp.iv.mpf(0)]*(D+1); cpdc=[mp.iv.mpf(0)]*(D+1); cprF=cprd=mp.iv.mpf(0)
    for cj,tj in zip(actx["ca_cp_iv"],actx["cpoles_iv"]):
      it=1/tj; tm=cj*it
      for m in range(1,D+1): cpc[m]+=tm; cpdc[m]+=m*tm; tm=-tm*it
      q=(w_hi/tj.a).b; iq=(1/(1-q)).b; acj=abs(cj).b
      cprF=(cprF+acj*(q**(D+1))*iq*inv_tA).b
      cprd=(cprd+acj*(q**(D+1))*((D+1)*iq+q*iq*iq)*inv_tA).b
    for m in range(1,D+1):
      Fr0=sad(Fr0,w_pr[m],cpc[m]); Fi0=sad(Fi0,w_pi[m],cpc[m])
      dGr0=sad(dGr0,w_pr[m],cpdc[m]); dGi0=sad(dGi0,w_pi[m],cpdc[m])
    Fr0=(Fr0[0],(Fr0[1]+cprF).b); Fi0=(Fi0[0],(Fi0[1]+cprF).b)
    dGr0=(dGr0[0],(dGr0[1]+cprd).b); dGi0=(dGi0[0],(dGi0[1]+cprd).b)
    dzr=sad(cs_,sc_(mp.iv.mpf(-1))); dzi=sn_
    dz_pr=[sc_(mp.iv.mpf(1))]; dz_pi=[sz()]
    for m in range(1,D+1): nr,ni=cm(dz_pr[-1],dz_pi[-1],dzr,dzi); dz_pr.append(nr); dz_pi.append(ni)
    tpc=[mp.iv.mpf(0)]*(D+1); tpsc=[mp.iv.mpf(0)]*(D+1); tprF=tprd=mp.iv.mpf(0)
    for cj,tj in zip(actx["ca_tp_iv"],actx["tpoles_iv"]):
      i2=1/(2+tj); tpc[0]+=cj*2*i2; tm2=cj*tj*i2*i2; td=tm2
      for m in range(1,D+1): tpc[m]+=tm2; tm2=-tm2*i2
      for m in range(D+1): tpsc[m]+=(m+1)*td; td=-td*i2
      q=(w_hi/(2+tj).a).b; tprF=(tprF+abs(cj).b*(q**(D+1))*2*inv_tA).b
      tprd=(tprd+abs(cj).b*(q**(D+1))*(D+2)*2*inv_tA).b
    tpdr=sz(); tpdi=sz()
    for m in range(D+1):
      Fr0=sad(Fr0,dz_pr[m],tpc[m]); Fi0=sad(Fi0,dz_pi[m],tpc[m])
      tpdr=sad(tpdr,dz_pr[m],tpsc[m]); tpdi=sad(tpdi,dz_pi[m],tpsc[m])
    tpdr,tpdi=cm(z1r,z1i,tpdr,tpdi)
    Fr0=(Fr0[0],(Fr0[1]+tprF).b); Fi0=(Fi0[0],(Fi0[1]+tprF).b)
    tpz=(sad(sml(sz1r,tpdr),sml(sz1i,tpdi),-1)); tpz=(tpz[0],(tpz[1]+tprd).b)
    szFr0=sad(szFr0,sml(tpz,sip(1,mp.iv.mpf(1))))
    fcr=[mp.iv.mpf(0)]*(D+1); fci=[mp.iv.mpf(0)]*(D+1); fzcr=[mp.iv.mpf(0)]*(D+1); ffF=ffz=mp.iv.mpf(0)
    for k in range(1,actx["D_A"]+1):
      ck=actx["ca_four_iv"][k]; kp=mp.iv.mpf(1)
      for m in range(D+1):
        if m>0: kp=kp*k/m
        if m%2==0: sg=1 if (m//2)%2==0 else -1; fcr[m]+=ck*kp*sg; fzcr[m]+=k*ck*kp*sg
        else: sg=1 if ((m-1)//2)%2==0 else -1; fci[m]+=ck*kp*sg
      tl=(abs(ck).b*((k*t_hi)**(D+1))/math.factorial(D+1)*2*inv_tA).b; ffF=(ffF+tl).b; ffz=(ffz+k*tl).b
    frs=sz(); fis=sz(); fzs=sz()
    for m in range(D+1): ix=k2i[(m,0,0,0)]; frs[0][ix]=fcr[m]; fis[0][ix]=fci[m]; fzs[0][ix]=fzcr[m]
    Fr0=sad(Fr0,(frs[0],ffF)); Fi0=sad(Fi0,(fis[0],ffF))
    szFr0=sad(szFr0,sml((fzs[0],ffz),sip(1,mp.iv.mpf(1))))
    hs=sip(1,mp.iv.mpf("0.5"))
    szFr0=sad(szFr0,sad(sml(hs,dGr0),sml(sc2,dGi0)))
    szFr_c=sad(sml(hs,dGrc),sml(sc2,dGic)); szFr_s=sad(sml(hs,dGrs),sml(sc2,dGis))
    def sup3(X):
      s=mp.iv.mpf(0)
      for ch in X:
        for i in range(M): s=(s+abs(ch[0][i]).b*tpow[i]).b
        s=(s+ch[1]*tA).b
      return s
    M_Fr_c=sup3((Fr0,Fr_c,Fr_s)); M_p_c=(sup3((Fi0,Fi_c,Fi_s))/mp.iv.cos(mp.iv.mpf("0.65")).a).b
    # Project primal dth(s), J_0(s), s*dth'(s) onto adjoint crest basis (a <= A_adj)!
    dth_s=sz(); dthp_s=sz(); J_s=sz(); dth_r=pr_cr["th_r"]; J_r=pr_cr["J_r"]
    p_av=pr_cr["a_vals"]; p_keys=pr_cr["keys"]
    pr_tA=mp.iv.exp(pr_cr["A_iv"]*mp.iv.log(t_hi)).b
    dth_rem=(dth_r*pr_tA*inv_tA).b; J_rem=(J_r*pr_tA*inv_tA).b; dthp_rem=(dth_r*pr_cr["A_iv"].b*pr_tA*inv_tA).b
    for j in range(pr_cr["NE"]):
      mt,ni=p_keys[j]; aj=p_av[j]
      c_th=pr_cr["th_c"][j]; c_J=pr_cr["J_c"][j]
      if all(mt[k]==0 for k in range(3,R_MU)) and float(mp.mpf(aj.a))<=A_adj+1e-9:
        ix=k2i[(ni,mt[0],mt[1],mt[2])]
        dth_s[0][ix]+=c_th; dthp_s[0][ix]+=aj*c_th; J_s[0][ix]+=c_J
      else:
        dth_rem=(dth_rem+abs(c_th).b*mp.iv.exp((aj-A_iv)*mp.iv.log(t_hi)).b).b
        dthp_rem=(dthp_rem+abs(c_th).b*aj.b*mp.iv.exp((aj-A_iv)*mp.iv.log(t_hi)).b).b
        J_rem=(J_rem+abs(c_J).b*mp.iv.exp((aj-A_iv)*mp.iv.log(t_hi)).b).b
    dth_s=(dth_s[0],dth_rem); dthp_s=(dthp_s[0],dthp_rem); J_s=(J_s[0],J_rem)
    # Exact cos(pi/6 + dth), sin(pi/6 + dth), 1/cos(th), 1/cos^2(th) up to A_adj!
    cd,sd=scs(dth_s); s3h=mp.iv.sqrt(3)/2; hf=mp.iv.mpf("0.5")
    cos_th=sad(sad(sz(),cd,s3h),sd,-hf); sin_th=sad(sad(sz(),cd,hf),sd,s3h)
    u_c0=sad(sad(sz(),cos_th,1/s3h),sc_(mp.iv.mpf(-1)))
    u_sup=(sum((abs(u_c0[0][i]).b*tpow[i]).b for i in range(1,M))+u_c0[1]*tA).b
    inv_u=sc_(mp.iv.mpf(1)); up=sc_(mp.iv.mpf(1))
    for m in range(1,D+1): up=sml(up,u_c0); inv_u=sad(inv_u,up,-1 if m%2 else 1)
    inv_u=(inv_u[0],(inv_u[1]+(u_sup**(D+1))/(1-u_sup)*inv_tA).b)
    sec_th=sad(sz(),inv_u,1/s3h); sec2_th=sml(sec_th,sec_th)
    J_sec=sml(J_s,sec_th); J_fst=sml(J_s,sml(sin_th,sml(dthp_s,sec2_th)))
    R0=sad(sad(sc_(mp.iv.mpf(1)/(3*mp.iv.pi)),Fr0,mp.iv.mpf(1)/3),sad(sml(J_sec,szFr0),sml(J_fst,Fi0)),-1)
    Rc=sad(sad(sz(),Fr_c,mp.iv.mpf(1)/3),sad(sml(J_sec,szFr_c),sml(J_fst,Fi_c)),-1)
    Rs=sad(sad(sz(),Fr_s,mp.iv.mpf(1)/3),sad(sml(J_sec,szFr_s),sml(J_fst,Fi_s)),-1)
    adj_err_cr=mp.iv.mpf(0)
    for ch in (R0,Rc,Rs):
      for i in range(M): adj_err_cr=(adj_err_cr+abs(ch[0][i]).b*tpow[i]*t_hi/(av[i]+1)).b
      adj_err_cr=(adj_err_cr+ch[1]*(t_hi**(A_adj+1))/(A_adj+1)).b
    # Exact int_0^{t_min} (LF/t) * (t*rho_0) dt
    l0=[mp.iv.mpf(0)]*M; lc=[mp.iv.mpf(0)]*M; ls=[mp.iv.mpf(0)]*M
    for i in range(M):
      a1=av[i]+1; den=a1*a1+omg*omg
      l0[i]=Fr0[0][i]/a1; lc[i]=(a1*Fr_c[0][i]-omg*Fr_s[0][i])/den; ls[i]=(omg*Fr_c[0][i]+a1*Fr_s[0][i])/den
    r_LF=((Fr0[1]+Fr_c[1]+Fr_s[1])/(A_adj+1)).b
    int_LR=mp.iv.mpf(0); lnt=mp.iv.log(t_min_iv)
    trho_c=pr_cr["trho_c"]; trho_r=pr_cr["trho_r"]; NEp=pr_cr["NE"]
    for j in range(1,NEp):
      cj=trho_c[j]
      if cj.a==0 and cj.b==0: continue
      aj=p_av[j]
      if float(mp.mpf((abs(cj).b*(t_hi**aj)).b))<1e-235: continue
      for i in range(M):
        at=av[i]+aj; tp=mp.iv.exp((at+1)*lnt); ol=omg*lnt; co=mp.iv.cos(ol); so=mp.iv.sin(ol)
        den=(at+1)*(at+1)+omg*omg
        if not (l0[i].a==0 and l0[i].b==0): int_LR+=cj*l0[i]*tp/(at+1)
        if not (lc[i].a==0 and lc[i].b==0): int_LR+=cj*lc[i]*tp*((at+1)*co+omg*so)/den
        if not (ls[i].a==0 and ls[i].b==0): int_LR+=cj*ls[i]*tp*((at+1)*so-omg*co)/den
    trho_sup=(sum((abs(trho_c[j]).b*(t_hi**p_av[j])).b for j in range(1,NEp))+trho_r*(t_hi**pr_cr["A_iv"])).b
    LFot_sup=(sum((abs(l0[i]).b+abs(lc[i]).b+abs(ls[i]).b)*tpow[i] for i in range(M))+r_LF*tA).b
    rem_LR=(t_hi*(LFot_sup*trho_r*(t_hi**pr_cr["A_iv"])/(pr_cr["A_iv"]+1)+trho_sup*r_LF*tA/(A_adj+1))).b
    int_LR+=mp.iv.mpf([-rem_LR,rem_LR])
    return {"int_LF_rho_crest":int_LR,"adj_err_crest":adj_err_cr,"M_Fr_crest":M_Fr_c,"M_p_crest":M_p_c}
  finally: mp.iv.dps=old

def main():
  _t0=time.time()
  mp.mp.dps=DPS_WORK; mp.iv.dps=DPS_WORK
  ctx=load_certificate()
  B=ctx["B"]; S=ctx["S"]; invSf=ctx["invS_f"]
  global iv_to_int_ball
  iv_to_int_ball=lambda x,_S=None,_inv=None: fast_iv_to_ball(x,B,S,invSf)
  actx=init_adjoint_ctx(ctx["mus_iv"])
  t_min_iv=4*mp.iv.atan2(mp.iv.exp(-mp.iv.mpf(X_MAX)),1)
  crest=verify_crest_cap(t_min_iv,ctx)
  I_cur=crest["I_tmin_iv"]; int_lnJ_tot=crest["int_lnJ_crest"]
  delta_panels=mp.iv.mpf(0); rho_main_max=mp.iv.mpf(0); tab_cache={}
  c_I_min=crest["c_I_crest"]; sin_max=mp_iv_to_f64(mp.iv.sin(mp.iv.mpf(crest["th_crest_hi"])))[1]
  bin_a=[]; bin_b=[]; bin_Ia_lo=[]; bin_Ib_hi=[]; bin_sin_lo=[]; bin_sin_hi=[]; bin_cos_hi=[]; pps=[]
  for p_idx,(xb,xa,rho0,rho1,rho2,n,radj,nadj) in enumerate(PANELS_SPEC):
    if n not in tab_cache: tab_cache[n]=precompute_cheb_table(n,ctx)
    tab=tab_cache[n]; u_iv=tab["u_iv"]
    xb_iv=mp.iv.mpf(xb); xa_iv=mp.iv.mpf(xa); xc_iv=(xb_iv+xa_iv)/2; hx_iv=(xb_iv-xa_iv)/2
    tl_iv=4*mp.iv.atan2(mp.iv.exp(-xb_iv),1); tr_iv=mp.iv.pi if xa==0.0 else 4*mp.iv.atan2(mp.iv.exp(-xa_iv),1)
    el=mp.iv.exp(-xb_iv); eh=mp.iv.exp(-xa_iv)
    pband=make_primal_pole_band(((2*el)/(1+el*el))**2,((2*eh)/(1+eh*eh))**2,ctx,64.0,148)
    M_th2,M_ph2=bound_theta_phi_on_ellipse_iv(xa,xb,rho2,ctx)
    tn=[]; dtn=[]; thn=[]; phn=[]; gn=[]; snn=[]; xn=[]
    for j in range(n):
      xj=xc_iv-hx_iv*u_iv[j]; ex=mp.iv.exp(-xj); tj=4*mp.iv.atan2(ex,1)
      dt=2*hx_iv/((ex+1/ex)/2); thj,phj=eval_theta_phi_banded(tj,ex,ctx,pband); sj=mp.iv.sin(thj)
      xn.append(xj); tn.append(tj); dtn.append(dt); thn.append(thj); phn.append(phj); snn.append(sj); gn.append(sj*dt)
    d_th=dct_cheb_iv(thn,tab,ctx); d_ph=dct_cheb_iv(phn,tab,ctx)
    r0i=mp.iv.mpf(rho0); r1i=mp.iv.mpf(rho1); r2i=mp.iv.mpf(rho2)
    def br_(da,mid,ri_,ro_,Mo):
      best=None; base=abs(da[0]/2-mid).b; pref=(2*Mo*ro_/(ro_-ri_)).b; rat=(ri_/ro_).b; rn=(rat**n).b
      sc=base; rp=mp.iv.mpf(1); cands={min(n-1,c) for c in (20,40,64,96,140,200,260,340,n-1)}
      for k in range(1,n):
        rp=(rp*ri_).b; sc=(sc+abs(da[k]).b*rp).b
        if k in cands:
          v=(sc+pref*((rat**(k+1))+rn)).b
          if best is None or v<best: best=v
      return best
    tmiv=mp.iv.mpf(mp.mpf((d_th[0]/2).mid)); R_th1=br_(d_th,tmiv,r1i,r2i,M_th2); assert float(mp.mpf(R_th1))<4.0
    a1=((r1i+1/r1i)/2).b; b1=((r1i-1/r1i)/2).b; x1m=(xc_iv-a1*hx_iv).a; x1M=(xc_iv+a1*hx_iv).b; v1M=(b1*hx_iv).b
    u1m=x1m if x1m>0 else (mp.iv.mpf(0) if x1M>=0 else (-x1M).a)
    Mg1=(_iv_cosh(R_th1)*(2*hx_iv/mp.iv.sqrt(_iv_sinh(u1m).a**2+mp.iv.cos(v1M).a**2).a)).b
    d_g=dct_cheb_iv(gn,tab,ctx); G=[mp.iv.mpf(0)]*(n+1)
    for k in range(1,n+1): G[k]=(d_g[k-1]-(d_g[k+1] if k+1<n else mp.iv.mpf(0)))/(2*k)
    g0h=sum(-(G[k] if k%2==0 else -G[k]) for k in range(1,n+1)); G[0]=2*g0h
    EIr=(8*Mg1/((r1i**(n-1))*(r1i-1))).b; Pn=eval_cheb_poly_at_nodes(G,tab,ctx)
    In=[I_cur+Pn[j]+mp.iv.mpf([-EIr,EIr]) for j in range(n)]
    Inx=I_cur+g0h+sum(G[1:],mp.iv.mpf(0))+mp.iv.mpf([-EIr,EIr])
    a0=((r0i+1/r0i)/2).b; b0=((r0i-1/r0i)/2).b; x0m=(xc_iv-a0*hx_iv).a; x0M=(xc_iv+a0*hx_iv).b; v0M=(b0*hx_iv).b
    u0m=x0m if x0m>0 else (mp.iv.mpf(0) if x0M>=0 else (-x0M).a); u0M=max(abs(x0m).b,abs(x0M).b)
    S0M=(2/mp.iv.sqrt(_iv_sinh(u0m).a**2+mp.iv.cos(v0M).a**2).a).b; Vt0=(v0M*S0M).b; dtM=(hx_iv*S0M).b
    if x0m>=1:
      em=mp.iv.exp(-x0m).b; eM=mp.iv.exp(-x0M).a; et=((em*em)/(3*(1-em*em))).b
      t0l=(4*eM*(1-et)).a; t0h=(4*em*(1+et)).b; at=(v0M+mp.iv.atan2(et,mp.iv.sqrt(1-et*et))).b
    else:
      trl=(4*mp.iv.atan2(mp.iv.exp(-x0M),1)).a; trh=(4*mp.iv.atan2(mp.iv.exp(-x0m),1)).b if x0m>=0 else (2*mp.iv.pi).b
      t0l=(trl-Vt0).a; t0h=mp.iv.sqrt(trh*trh+Vt0*Vt0).b; at=mp.iv.atan2(Vt0,t0l).b
    assert t0l>0
    R_th0=br_(d_th,tmiv,r0i,r2i,M_th2); sm=mp.iv.sin(tmiv); dl=abs(I_cur-sm*tl_iv).b; di=(_iv_sinh(R_th0)*(1+a0)*dtM).b
    JlA=(sm-(dl+di)/t0l).a; JhA=(sm+(dl+di)/t0l).b
    mI=min(n-1,80); Gm=[mp.iv.mpf(0)]*(mI+2)
    for k in range(1,mI+2): Gm[k]=(d_g[k-1]-(d_g[k+1] if k+1<=mI else mp.iv.mpf(0)))/(2*k)
    gmh=sum(-(Gm[k] if k%2==0 else -Gm[k]) for k in range(1,mI+2))
    EI0=((1+a0)*2*Mg1*r1i/(r1i-r0i)*(((r0i/r1i)**(mI+1))+((r0i/r1i)**n))).b
    Imiv=mp.iv.mpf(mp.mpf((I_cur+gmh).mid)); RI0=(EI0+abs(I_cur+gmh-Imiv).b).b; rp=mp.iv.mpf(1)
    for k in range(1,mI+2): rp=(rp*r0i).b; RI0=(RI0+abs(Gm[k]).b*rp).b
    I0l=(Imiv-RI0).a; I0h=(abs(Imiv)+RI0).b; JlB=mp.iv.mpf(-1); JhB=mp.iv.mpf(1e9)
    if I0l>0 and RI0<Imiv:
      rI=(RI0/Imiv).b; aI=mp.iv.atan2(rI,mp.iv.sqrt(1-rI*rI)).b
      if (aI+at).b<mp.iv.mpf("1.45"): JlB=((I0l/t0h)*mp.iv.cos(aI+at)).a; JhB=(I0h/t0l).b
    Jl=JlA if JlA>=JlB else JlB; Jh=JhB if (JlB>0 and JhB<JhA) else JhA; assert Jl>mp.iv.mpf("0.02")
    Mph0=(abs(d_ph[0]/2).b+br_(d_ph,mp.iv.mpf(mp.mpf((d_ph[0]/2).mid)),r0i,r2i,M_ph2)).b
    Mrho0=(_iv_cosh(R_th0)/(3*Jl*t0l)+_iv_cosh(u0M)/6+Mph0).b
    lnb=max(abs(mp.iv.log(Jl)).b,abs(mp.iv.log(Jh)).b); MlnJ0=((lnb+mp.iv.pi/2)*dtM).b
    rhon=[]; lnjn=[]
    for j in range(n):
      tj=tn[j]; Jj=In[j]/tj; exj=mp.iv.exp(-xn[j]); omtc=1-(tj/2)*((1/exj-exj)/2)
      rhon.append(((snn[j]-Jj)/Jj+omtc)/(3*tj)-phn[j]); lnjn.append(mp.iv.log(Jj)*dtn[j])
    d_rho=dct_cheb_iv(rhon,tab,ctx); Erho=(4*Mrho0/((r0i**(n-1))*(r0i-1))).b
    rsup=cheb_sup_iv(d_rho,Erho)
    d_lnJ=dct_cheb_iv(lnjn,tab,ctx); ElnJ=(8*MlnJ0/((r0i**(n-1))*(r0i-1))).b
    plnJ=d_lnJ[0]
    for k in range(2,n,2): plnJ+=(2*d_lnJ[k])/(1-k*k)
    int_lnJ_tot+=plnJ+mp.iv.mpf([-ElnJ,ElnJ])
    if float(mp.mpf(tr_iv.b))<0.1: delta_panels=(delta_panels+mp.iv.mpf("0.562")*tr_iv.b*rsup).b
    elif rsup>rho_main_max: rho_main_max=rsup
    Eth=(4*M_th2/((r2i**(n-1))*(r2i-1))).b; Edth=(16*M_th2*(n*n)/((r2i**n)*((1-1/r2i)**3))).b
    ddi=Edth
    for k in range(1,n): ddi=(ddi+(k*k)*abs(d_th[k]).b).b
    dmax=up_f(float(mp.mpf(ddi))); Ethf=up_f(float(mp.mpf(Eth))); lastm=False
    if xa==0.0:
      dtp=[mp.iv.mpf(0)]*(n-1)
      for k in range(n-2,-1,-1): dtp[k]=(dtp[k+2] if k+2<n-1 else mp.iv.mpf(0))+2*(k+1)*d_th[k+1]
      dmh=((dtp[0]/2).b+Edth).b
      for k in range(1,n-1): dmh=(dmh+abs(dtp[k]).b).b
      assert dmh<mp.iv.mpf("-1e-4"); lastm=True
    ul=[-1.0]+[mp_iv_to_f64(u_iv[n-1-m])[0] for m in range(n)]+[1.0]
    uh=[-1.0]+[mp_iv_to_f64(u_iv[n-1-m])[1] for m in range(n)]+[1.0]
    st_=max(1,n//40); idxs=list(range(0,n+1,st_))
    if idxs[-1]!=n+1: idxs.append(n+1)
    od=mp.iv.dps; mp.iv.dps=20
    try:
      for mi in range(len(idxs)-1):
        ia,ib=idxs[mi],idxs[mi+1]; taf=mp_iv_to_f64(tl_iv if ia==0 else tn[n-ia])[0]
        tbf=mp_iv_to_f64(tr_iv if ib==n+1 else tn[n-ib])[1]
        jl=max(0,n-ib); jh=min(n-1,n-1-max(0,ia-1))
        tvl=min(mp_iv_to_f64(thn[j])[0] for j in range(jl,jh+1)); tvh=max(mp_iv_to_f64(thn[j])[1] for j in range(jl,jh+1))
        pad=up_f(up_f(up_f(uh[ib]-ul[ia])*dmax)+Ethf)
        if lastm: thl=0.0 if ib==n+1 else max(0.0,mp_iv_to_f64(thn[n-ib])[0]); thh=up_f(tvh+pad)
        else: thl=dn_f(tvl-pad); thh=up_f(tvh+pad); assert thl>0.0
        assert thh<0.65
        Ial=mp_iv_to_f64(I_cur if ia==0 else In[n-ia])[0]; Ibh=mp_iv_to_f64(Inx if ib==n+1 else In[n-ib])[1]
        c_I_min=min(c_I_min,dn_f(Ial/tbf))
        slo,shi=mp_iv_to_f64(mp.iv.sin(mp.iv.mpf([max(0.0,thl),thh])))
        chi=min(1.0,mp_iv_to_f64(mp.iv.cos(mp.iv.mpf(max(0.0,thl))))[1]); sin_max=max(sin_max,shi)
        bin_a.append(taf); bin_b.append(tbf); bin_Ia_lo.append(Ial); bin_Ib_hi.append(Ibh)
        bin_sin_lo.append(max(0.0,slo)); bin_sin_hi.append(shi); bin_cos_hi.append(chi)
    finally: mp.iv.dps=od
    pps.append({
      "xb":xb,"xa":xa,"xc_iv":xc_iv,"hx_iv":hx_iv,"t_left_iv":tl_iv,"t_right_iv":tr_iv,
      "radj":radj,"nadj":nadj,"d_th":d_th,"d_rho":d_rho,"G_I":G,"I_cur":I_cur,
      "d_rhodt":dct_cheb_iv([rhon[j]*dtn[j] for j in range(n)],tab,ctx),
      "dtdu_max_0":dtM,"E_rho_real":Erho,"E_I_real":EIr,"E_th_real":Eth,"E_dth_real":Edth,
      "rho_sup":rsup,"th_mid_iv":tmiv,"R_th0":R_th0,"R_th1":R_th1,"rho0":rho0,"rho1":rho1,"rho2":rho2,"u0M":u0M,"I0_hi":I0h,"dth_du_max":ddi,"M_rho0":Mrho0,
    })
    I_cur=Inx
  delta_total=(crest["delta_crest"]+delta_panels+(mp.iv.pi.b/2)*rho_main_max).b
  int_lnI_iv=int_lnJ_tot+mp.iv.pi*(mp.iv.log(mp.iv.pi)-1)
  info={
    "delta":delta_total,"delta_crest":crest["delta_crest"],"delta_panels":delta_panels,"rho_main_max":rho_main_max,
    "I_pi_iv":I_cur,"int_lnI_iv":int_lnI_iv,"c_I":c_I_min,"sin_max":sin_max,
    "th_crest_lo":crest["th_crest_lo"],"th_crest_hi":crest["th_crest_hi"],
    "bin_a":np.array(bin_a,dtype=np.float64),"bin_b":np.array(bin_b,dtype=np.float64),
    "bin_Ia_lo":np.array(bin_Ia_lo,dtype=np.float64),"bin_Ib_hi":np.array(bin_Ib_hi,dtype=np.float64),
    "bin_sin_lo":np.array(bin_sin_lo,dtype=np.float64),"bin_sin_hi":np.array(bin_sin_hi,dtype=np.float64),
    "bin_cos_hi":np.array(bin_cos_hi,dtype=np.float64),
  }
  q_0,q1,q2=verify_contraction_direct(info); assert q_0<0.95
  r_f=max(1e-12,float(mp.mpf((2*delta_total/(1-q_0)).b))); c_I=info["c_I"]
  assert r_f<dn_f(0.5*c_I) and up_f(0.65+r_f)<0.66
  c_Imr=dn_f(c_I-r_f); C1=up_f(1.0/dn_f(c_I*c_Imr))
  C2=up_f(up_f(1.0/dn_f(c_Imr*c_Imr))+up_f(up_f(info["sin_max"]/dn_f(c_I*c_Imr))*up_f(up_f(1.0/c_Imr)+up_f(1.0/c_I))))
  cos066_lo=mp_iv_to_f64(mp.iv.cos(mp.iv.mpf("0.66")))[0]
  C_pert=up_f(up_f((PI_IV[1]/6.0)*up_f(C1+C2))+up_f(q_0/cos066_lo))
  q_ball=up_f(q_0+up_f(C_pert*r_f)); assert q_ball<1.0
  r_star=(delta_total/mp.iv.mpf(dn_f(1.0-q_ball))).b; assert r_star<=mp.iv.mpf(r_f)
  ln_s0=mp.iv.log(mp.iv.mpf(3)/(4*mp.iv.pi))+(mp.iv.mpf(2)/3)*mp.iv.log(info["I_pi_iv"])+info["int_lnI_iv"]/(3*mp.iv.pi)
  print(f"[timing] primal={time.time()-_t0:.1f}s",file=sys.stderr,flush=True); _tp=time.time()
  # --- ADJOINT VERIFICATION ---
  Sa=actx["S"]; invSa=actx["invS"]; invSaf=actx["invS_f"]
  Fi_pi=(mp.iv.pi/2)*actx["ta_iv"][0]; bc_err=abs(mp.iv.mpf(2)/3-(-Fi_pi)*info["I_pi_iv"]).b
  ccap=verify_adjoint_crest_cap(t_min_iv,actx,crest,A_adj=4.0)
  print(f"[timing] ccap={time.time()-_tp:.1f}s",file=sys.stderr,flush=True); _tp=time.time()
  sig0_iv=mp.iv.mpf(1)/(1<<SIG_POW)
  tcap=verify_adjoint_trough_cap(sig0_iv,actx,pps[-1],D_tr=18)
  print(f"[timing] tcap={time.time()-_tp:.1f}s",file=sys.stderr,flush=True); _tp=time.time()
  for pp in pps:
    pp["p_th"]=prep_int_cheb(pp["d_th"],B_ADJ,Sa,invSaf)
    pp["p_dth"]=prep_deriv_cheb(pp["d_th"],B_ADJ,Sa,invSaf)
    pp["p_GI"]=prep_int_cheb(pp["G_I"],B_ADJ,Sa,invSaf)
  p_rho_last=[prep_int_cheb(pps[k]["d_rho"],B,S,invSf) for k in (-2,-1)]
  int_LF_rho=ccap["int_LF_rho_crest"]+tcap["int_LF_rho_trough"]
  adj_err_int=(ccap["adj_err_crest"]+tcap["adj_err_trough"]).b
  M_Fr_max=max(ccap["M_Fr_crest"],tcap["M_Fr_trough"])
  M_p_max=max(ccap["M_p_crest"],tcap["M_p_trough"])
  LF_cur=tcap["LF_sig0"]; atabs={}
  def gtab(na):
    if na not in atabs: atabs[na]=precompute_cheb_table(na,ctx)
    return atabs[na]
  # Dyadic trough panels [2^-34, sig(x=0.125)] strictly inside P40 [0.0, 0.25] with exact E_int_prod_tr!
  sig_cut=mp.iv.pi-4*mp.iv.atan2(mp.iv.exp(-mp.iv.mpf("0.125")),1)
  edges_sig=[]; sc_=sig0_iv
  while float(mp.mpf((2*sc_).b))<float(mp.mpf(sig_cut.a)): edges_sig.append((sc_,2*sc_)); sc_=2*sc_
  edges_sig.append((sc_,sig_cut))
  def _rect_in_ell(xl,xh,vh,pp,r_e=None):
    xc=float(mp.mpf(pp["xc_iv"].mid)); hx=float(mp.mpf(pp["hx_iv"].mid)); r0=pp["rho0"] if r_e is None else r_e
    ae=(r0+1/r0)*0.5*hx; be=(r0-1/r0)*0.5*hx
    return all(((xv-xc)/ae)**2+(vh/be)**2<=0.9999 for xv in (xl,xh))
  def _rigorous_M_R(MF,MzF,pp,r_in):
    r1=pp["rho1"]; assert r_in<r1
    cos_lo=mp.iv.cos(abs(pp["th_mid_iv"]).b+pp["R_th0"]).a; assert cos_lo>mp.iv.mpf("0.1")
    sin_hi=_iv_cosh(pp["R_th0"]).b
    a1=(r1+1/r1)*0.5; b1=(r1-1/r1)*0.5; ai=(r_in+1/r_in)*0.5; d_safe=(b1/a1)*(a1-ai)
    thp_ell=(pp["R_th1"]/d_safe*_iv_cosh(pp["u0M"]).b/(2*pp["hx_iv"].a)).b
    return (pp["I0_hi"]*(MzF/cos_lo+MF*sin_hi*thp_ell/(cos_lo*cos_lo))+MF/3+1/(3*mp.iv.pi.a)).b
  def _bound_rho_ell(pp,r_in):
    dr=pp["d_rho"]; n_=len(dr); r0=mp.iv.mpf(pp["rho0"]); ri=mp.iv.mpf(r_in); Mr=pp["M_rho0"]
    pref=(2*Mr*r0/(r0-ri)).b; rat=(ri/r0).b; rn=(rat**n_).b
    sc=abs(dr[0]/2).b; rp=mp.iv.mpf(1); best=None
    cands={min(n_-1,c) for c in (40,80,120,160,200,260,320,380,440,n_-1)}
    for k in range(1,n_):
      rp=(rp*ri).b; sc=(sc+abs(dr[k]).b*rp).b
      if k in cands:
        v=(sc+pref*((rat**(k+1))+rn)).b
        if best is None or v<best: best=v
    return best
  rho_ell_cache={}
  def _get_rho_ell(r_in):
    if r_in not in rho_ell_cache: rho_ell_cache[r_in]=_bound_rho_ell(pps[-1],r_in)
    return rho_ell_cache[r_in]
  def _sig_rect_x(sa_f,sb_f,r_cand):
    ar=(r_cand+1/r_cand)*0.5; br=(r_cand-1/r_cand)*0.5; sc_f=(sa_f+sb_f)*0.5; hs_f=(sb_f-sa_f)*0.5
    xls=sc_f-ar*hs_f; xhs=sc_f+ar*hs_f; ym=br*hs_f
    if xls<=0 or xhs>=1.45: return None
    dx=ym/(2*math.cos(xhs*0.5))
    xl=float(mp.mpf((-mp.iv.log(mp.iv.tan((mp.iv.pi-mp.iv.mpf(xls))/4))).a))-dx
    xh=float(mp.mpf((-mp.iv.log(mp.iv.tan((mp.iv.pi-mp.iv.mpf(xhs))/4))).b))+dx
    return (xl,xh,dx)
  E_R_tr_max=mp.iv.mpf(0); E_LF_tr_max=mp.iv.mpf(0); E_int_prod_max=mp.iv.mpf(0); E_R_x_max=mp.iv.mpf(0); E_LF_x_max=mp.iv.mpf(0)
  p_rho_p40=p_rho_last[1]
  for sa_iv,sb_iv in edges_sig:
    sc_iv=(sa_iv+sb_iv)/2; hs_iv=(sb_iv-sa_iv)/2; s_lo=mp.iv.pi-sb_iv; s_hi=mp.iv.pi-sa_iv
    sa_f=float(mp.mpf(sa_iv.a)); sb_f=float(mp.mpf(sb_iv.b))
    rho_tr=4.0; rect=_sig_rect_x(sa_f,sb_f,rho_tr); assert rect is not None and _rect_in_ell(rect[0],rect[1],rect[2],pps[-1])
    na_tr=124; tab_tr=gtab(na_tr); u_tr=tab_tr["u_iv"]
    MF,MzF=bound_F_on_sig_ellipse_iv(sa_f,sb_f,rho_tr,actx)
    M_R_tr=_rigorous_M_R(MF,MzF,pps[-1],pps[-1]["rho0"])
    E_R_tr=(4*M_R_tr/((mp.iv.mpf(rho_tr)**(na_tr-1))*(mp.iv.mpf(rho_tr)-1))).b
    bcp=_build_adj_pole_band(actx["cpoles"],actx["ca_cp_iv"],s_lo,s_hi,False,B_ADJ,invSa,invSaf,16.0,86)
    btp=_build_adj_pole_band(actx["tpoles"],actx["ca_tp_iv"],s_lo,s_hi,True,B_ADJ,invSa,invSaf,16.0,86)
    Frn=[]; Ran=[]; rhon=[]
    for j in range(na_tr):
      sig_j=sc_iv-hs_iv*u_tr[j]; sj=mp.iv.pi-sig_j
      Frj,Fij,zFrj,_=eval_F_dF_int(sj,actx,bcp,btp,_eval_adj_pole_band)
      xj=-mp.iv.log(mp.iv.tan(sj/4)); pp=pps[-1]
      upj=(pp["xc_iv"]-xj)/pp["hx_iv"]; uB,uR=fast_iv_to_ball(upj,B_ADJ,Sa,invSaf)
      thj=eval_int_cheb(pp["p_th"],uB,uR,B_ADJ,Sa,invSa,invSaf,pp["E_th_real"])
      dth_du=eval_int_cheb(pp["p_dth"],uB,uR,B_ADJ,Sa,invSa,invSaf,pp["E_dth_real"])
      exj=mp.iv.exp(-xj); thpj=dth_du/(2*pp["hx_iv"]/((exj+1/exj)/2))
      Ij=pp["I_cur"]+eval_int_cheb(pp["p_GI"],uB,uR,B_ADJ,Sa,invSa,invSaf,pp["E_I_real"])
      uBW,uRW=fast_iv_to_ball(upj,B,S,invSf); rhoj=eval_int_cheb(p_rho_p40,uBW,uRW,B,S,ctx["invS_iv"],invSf,pp["E_rho_real"])
      cj=mp.iv.cos(thj); snj=mp.iv.sin(thj); radjj=Ij*((-zFrj*cj-Fij*snj*thpj)/(cj*cj))+Frj/3+1/(3*mp.iv.pi)
      Frn.append(Frj*hs_iv); Ran.append(radjj); rhon.append(rhoj*hs_iv)
      if abs(Frj).b>M_Fr_max: M_Fr_max=abs(Frj).b
      pa=abs(Fij/cj).b
      if pa>M_p_max: M_p_max=pa
    d_Fr=dct_cheb_iv(Frn,tab_tr,ctx); G_LF=[mp.iv.mpf(0)]*(na_tr+1)
    for k in range(1,na_tr+1): G_LF[k]=(d_Fr[k-1]-(d_Fr[k+1] if k+1<na_tr else mp.iv.mpf(0)))/(2*k)
    g0h=sum(-(G_LF[k] if k%2==0 else -G_LF[k]) for k in range(1,na_tr+1)); g1h=sum(G_LF[1:],mp.iv.mpf(0))
    dLF=sum((2*d_Fr[k] if k>0 else d_Fr[0])/(1-k*k) for k in range(0,na_tr,2))
    E_LF_tr=(8*MF*hs_iv.b/((mp.iv.mpf(rho_tr)**(na_tr-1))*(mp.iv.mpf(rho_tr)-1))).b
    if E_R_tr>E_R_tr_max: E_R_tr_max=E_R_tr
    if E_LF_tr>E_LF_tr_max: E_LF_tr_max=E_LF_tr
    LF_nx=LF_cur-dLF+mp.iv.mpf([-E_LF_tr,E_LF_tr]); G_LF[0]=2*g0h
    PLFc=[c for c in G_LF]; PLFc[0]+=2*(LF_cur-g0h-g1h)
    PLF_sup_real=cheb_sup_iv(PLFc,mp.iv.mpf(0))
    # Exact Clenshaw-Curtis truncation error of int P_LF * rho_0 on E_{r_q} using M_rho_ell on P40 E_{r_in}!
    def _plf_ell_bound(rq_):
      rq_iv=mp.iv.mpf(rq_); s_=abs(PLFc[0]/2).b; rp_=mp.iv.mpf(1)
      for k_ in range(1,len(PLFc)): rp_=(rp_*rq_iv).b; s_=(s_+abs(PLFc[k_]).b*rp_).b
      return s_
    # First check directly at (rho_tr=4.0, na_tr=124)!
    def _find_prod_err(rq_,nq_):
      rc_= _sig_rect_x(sa_f,sb_f,rq_)
      if rc_ is None: return None
      for ri_ in (1.05,1.10,1.15,1.25,1.35):
        if _rect_in_ell(rc_[0],rc_[1],rc_[2],pps[-1],ri_):
          Mr_=_get_rho_ell(ri_); Mp_=_plf_ell_bound(rq_)
          return (8*Mp_*Mr_*hs_iv.b/((mp.iv.mpf(rq_)**(nq_-1))*(mp.iv.mpf(rq_)-1))).b
      return None
    ep_direct=_find_prod_err(rho_tr,na_tr)
    if ep_direct is not None and ep_direct<=mp.iv.mpf("1e-209"):
      PLF=eval_cheb_poly_at_nodes(G_LF,tab_tr,ctx)
      LFn=[LF_cur+PLF[j]-(g0h+g1h) for j in range(na_tr)]
      d_pr=dct_cheb_iv([LFn[j]*rhon[j] for j in range(na_tr)],tab_tr,ctx)
      for k in range(0,na_tr,2): int_LF_rho+=(2*d_pr[k] if k>0 else d_pr[0])/(1-k*k)
      E_int_p=ep_direct
    else:
      # Pick smallest n_q (pure polynomial evaluation, zero eval_F_dF_int!) giving E_int_prod <= 1e-209!
      best_q=None
      for rq_ in (4.0,3.5,3.0,2.5,2.0,1.7):
        rc_=_sig_rect_x(sa_f,sb_f,rq_)
        if rc_ is None: continue
        for ri_ in (1.05,1.10,1.15,1.25,1.35):
          if _rect_in_ell(rc_[0],rc_[1],rc_[2],pps[-1],ri_):
            Mr_=_get_rho_ell(ri_); Mp_=_plf_ell_bound(rq_)
            # solve 8*Mp*Mr*hs / (rq^(nq-1)*(rq-1)) <= 1e-209
            fac_=(8*Mp_*Mr_*hs_iv.b/(mp.iv.mpf(rq_)-1)*mp.iv.mpf("1e209")).b
            nq_=max(na_tr,int(math.ceil(float(mp.log(mp.mpf(fac_))/math.log(rq_))))+2)
            if best_q is None or nq_<best_q[0]: best_q=(nq_,rq_,ri_,Mr_,Mp_)
            break
      assert best_q is not None,(sa_f,sb_f)
      nq_,rq_,ri_,Mr_,Mp_=best_q
      tab_q=gtab(nq_); u_q=tab_q["u_iv"]
      p_plf=prep_int_cheb(PLFc,B,S,invSf)
      pr_q=[]
      for j in range(nq_):
        sig_j=sc_iv-hs_iv*u_q[j]; sj=mp.iv.pi-sig_j
        xj=-mp.iv.log(mp.iv.tan(sj/4)); upj=(pps[-1]["xc_iv"]-xj)/pps[-1]["hx_iv"]
        uBW,uRW=fast_iv_to_ball(upj,B,S,invSf)
        rhoj=eval_int_cheb(p_rho_p40,uBW,uRW,B,S,ctx["invS_iv"],invSf,pps[-1]["E_rho_real"])
        uBq,uRq=fast_iv_to_ball(u_q[j],B,S,invSf)
        plfj=eval_int_cheb(p_plf,uBq,uRq,B,S,ctx["invS_iv"],invSf,mp.iv.mpf(0))
        pr_q.append(plfj*rhoj*hs_iv)
      d_pr=dct_cheb_iv(pr_q,tab_q,ctx)
      for k in range(0,nq_,2): int_LF_rho+=(2*d_pr[k] if k>0 else d_pr[0])/(1-k*k)
      E_int_p=(8*Mp_*Mr_*hs_iv.b/((mp.iv.mpf(rq_)**(nq_-1))*(mp.iv.mpf(rq_)-1))).b
    if E_int_p>E_int_prod_max: E_int_prod_max=E_int_p
    E_prod_tr=(2*hs_iv.b*(E_LF_tr*pps[-1]["rho_sup"]+PLF_sup_real*pps[-1]["E_rho_real"])+E_int_p).b
    int_LF_rho+=mp.iv.mpf([-E_prod_tr,E_prod_tr])
    adj_err_int=(adj_err_int+(sb_iv-sa_iv)*cheb_sup_iv(dct_cheb_iv(Ran,tab_tr,ctx),E_R_tr)).b
    LF_cur=LF_nx
  print(f"[timing] trough={time.time()-_tp:.1f}s ({len(edges_sig)} panels)",file=sys.stderr,flush=True); _tp=time.time()
  # Extra exact x-panel A40_hi = [0.25, 0.125]:
  # P_rho has deg < 535 (exact on [0.125,0.25]); dt/du = 2*hx/cosh(x) is analytic on E_{r_dt=10} (|Im x|<=0.31<pi/2),
  # so deg-224 Q_dt has |Q_dt - dt/du| <= E_Qdt ~ 6e-226, and P_rho*Q_dt has deg < 759 < 768 (ZERO aliasing at n_h=768!).
  xb_h,xa_h=0.25,0.125; xc_h=mp.iv.mpf("0.1875"); hx_h=mp.iv.mpf("0.0625")
  assert _rect_in_ell(0.1875-1.45*0.0625,0.1875+1.45*0.0625,1.05*0.0625,pps[-1])
  n_h=768; tab_h=gtab(n_h); u_h=tab_h["u_iv"]
  rdt_h=[]
  for j in range(n_h):
    xj=xc_h-hx_h*u_h[j]; upj=(pps[-1]["xc_iv"]-xj)/pps[-1]["hx_iv"]
    exj=mp.iv.exp(-xj); dtj=2*hx_h/((exj+1/exj)/2)
    uBW,uRW=fast_iv_to_ball(upj,B,S,invSf)
    rhoj=eval_int_cheb(p_rho_p40,uBW,uRW,B,S,ctx["invS_iv"],invSf,pps[-1]["E_rho_real"])
    rdt_h.append(rhoj*dtj)
  d_rhodt_h=dct_cheb_iv(rdt_h,tab_h,ctx)
  r_dt_h=mp.iv.mpf(10); dt_max_h=(2*hx_h/mp.iv.cos(mp.iv.mpf("0.32")).a).b
  E_Qdt=(4*dt_max_h/((r_dt_h**224)*(r_dt_h-1))).b
  E_rhodt_h=(10*(pps[-1]["E_rho_real"]*dt_max_h+(pps[-1]["rho_sup"]+pps[-1]["E_rho_real"])*E_Qdt)).b
  x_panels=[{
    "xb":xb_h,"xa":xa_h,"xc_iv":xc_h,"hx_iv":hx_h,
    "t_left_iv":4*mp.iv.atan2(mp.iv.exp(-mp.iv.mpf(xb_h)),1),"t_right_iv":4*mp.iv.atan2(mp.iv.exp(-mp.iv.mpf(xa_h)),1),
    "radj":2.5,"nadj":195,"d_rhodt":d_rhodt_h,"E_rhodt_real":E_rhodt_h,
    "rho_dt_sup":(pps[-1]["rho_sup"]*dt_max_h).b,"pp_src":pps[-1],
  }]+[{"xb":pp["xb"],"xa":pp["xa"],"xc_iv":pp["xc_iv"],"hx_iv":pp["hx_iv"],
       "t_left_iv":pp["t_left_iv"],"t_right_iv":pp["t_right_iv"],
       "radj":pp["radj"],"nadj":pp["nadj"],"d_rhodt":pp["d_rhodt"],
       "E_rhodt_real":(pp["E_rho_real"]*pp["dtdu_max_0"]).b,
       "rho_dt_sup":(pp["rho_sup"]*pp["dtdu_max_0"]).b,"pp_src":pp,
  } for pp in reversed(pps[:-1])]
  # 41 main x-panels backwards: [0.25,0.125], P39 [0.5,0.25], P38..P00 [0.75..43.0]
  for xp in x_panels:
    pp=xp["pp_src"]; xc_iv=xp["xc_iv"]; hx_iv=xp["hx_iv"]; s_lo=xp["t_left_iv"]; s_hi=xp["t_right_iv"]
    ra=xp["radj"]; na=xp["nadj"]; tab=gtab(na); ux=tab["u_iv"]
    MF,MzF=bound_F_on_x_ellipse_iv(xp["xa"],xp["xb"],ra,actx)
    M_R_x=_rigorous_M_R(MF,MzF,pp,pp["rho0"] if xp["xa"]==0.125 else ra)
    E_R_x=(4*M_R_x/((mp.iv.mpf(ra)**(na-1))*(mp.iv.mpf(ra)-1))).b
    dt_m_x=dt_max_h if xp["xa"]==0.125 else pp["dtdu_max_0"]
    E_LF_x=(8*MF*dt_m_x/((mp.iv.mpf(ra)**(na-1))*(mp.iv.mpf(ra)-1))).b
    if E_R_x>E_R_x_max: E_R_x_max=E_R_x
    if E_LF_x>E_LF_x_max: E_LF_x_max=E_LF_x
    bcp=_build_adj_pole_band(actx["cpoles"],actx["ca_cp_iv"],s_lo,s_hi,False,B_ADJ,invSa,invSaf,16.0,86)
    btp=_build_adj_pole_band(actx["tpoles"],actx["ca_tp_iv"],s_lo,s_hi,True,B_ADJ,invSa,invSaf,16.0,86)
    Frdt=[]; Ran=[]
    for j in range(na):
      uj=ux[j]; xj=xc_iv-hx_iv*uj; exj=mp.iv.exp(-xj); sj=4*mp.iv.atan2(exj,1)
      dtj=2*hx_iv/((exj+1/exj)/2); Frj,Fij,zFrj,_=eval_F_dF_int(sj,actx,bcp,btp,_eval_adj_pole_band)
      upj=uj if pp["xc_iv"]==xc_iv else (pp["xc_iv"]-xj)/pp["hx_iv"]
      uB,uR=fast_iv_to_ball(upj,B_ADJ,Sa,invSaf)
      thj=eval_int_cheb(pp["p_th"],uB,uR,B_ADJ,Sa,invSa,invSaf,pp["E_th_real"])
      dth_du=eval_int_cheb(pp["p_dth"],uB,uR,B_ADJ,Sa,invSa,invSaf,pp["E_dth_real"])
      dt_src=dtj if pp["hx_iv"]==hx_iv else 2*pp["hx_iv"]/((exj+1/exj)/2)
      Ij=pp["I_cur"]+eval_int_cheb(pp["p_GI"],uB,uR,B_ADJ,Sa,invSa,invSaf,pp["E_I_real"])
      cj=mp.iv.cos(thj); snj=mp.iv.sin(thj); radjj=Ij*((-zFrj*cj-Fij*snj*(dth_du/dt_src))/(cj*cj))+Frj/3+1/(3*mp.iv.pi)
      Frdt.append(Frj*dtj); Ran.append(radjj)
      if abs(Frj).b>M_Fr_max: M_Fr_max=abs(Frj).b
      pa=abs(Fij/cj).b
      if pa>M_p_max: M_p_max=pa
    d_Fr=dct_cheb_iv(Frdt,tab,ctx); G_LF=[mp.iv.mpf(0)]*(na+1)
    for k in range(1,na+1): G_LF[k]=(d_Fr[k-1]-(d_Fr[k+1] if k+1<na else mp.iv.mpf(0)))/(2*k)
    g0h=sum(-(G_LF[k] if k%2==0 else -G_LF[k]) for k in range(1,na+1)); g1h=sum(G_LF[1:],mp.iv.mpf(0)); P1=g0h+g1h
    G_LF[0]=2*g0h; LFc=[c for c in G_LF]; LFc[0]+=2*(LF_cur-P1); LF_nx=LF_cur-P1+mp.iv.mpf([-E_LF_x,E_LF_x])
    LF_sup=cheb_sup_iv(LFc,E_LF_x)
    int_LF_rho+=cheb_inner_product_iv(LFc,E_LF_x,LF_sup,xp["d_rhodt"],xp["E_rhodt_real"],xp["rho_dt_sup"])
    adj_err_int=(adj_err_int+(s_hi-s_lo)*cheb_sup_iv(dct_cheb_iv(Ran,tab,ctx),E_R_x)).b
    LF_cur=LF_nx
  print(f"[timing] xpanels={time.time()-_tp:.1f}s total={time.time()-_t0:.1f}s",file=sys.stderr,flush=True)
  eta_I=(r_star/mp.iv.mpf(c_I)).b
  adj_lin_err=(eta_I*(adj_err_int+bc_err)).b
  C_quad=(1/(2*mp.iv.mpf(c_I))+1/(2*mp.iv.mpf(c_I)**2*(1-eta_I))+(mp.iv.pi/2)*M_p_max+(mp.iv.pi/3)*((mp.iv.mpf(c_I)+1)/(mp.iv.mpf(c_I)**2*(mp.iv.mpf(c_I)-r_star)))*M_Fr_max).b
  quad_err=(C_quad*r_star*r_star).b; tot_ln_err=(adj_lin_err+quad_err).b
  s_ext=mp.iv.exp(ln_s0-int_LF_rho+mp.iv.mpf([-tot_ln_err,tot_ln_err]))
  sc_=10**D_OUT; scaled=s_ext*sc_
  lo_i=int(mp.floor(mp.mpf(scaled.a)))
  while mp.iv.mpf(lo_i)>scaled.a: lo_i-=1
  hi_i=int(mp.ceil(mp.mpf(scaled.b)))
  while mp.iv.mpf(hi_i)<scaled.b: hi_i+=1
  assert mp.iv.mpf(lo_i)/sc_<=s_ext.a and s_ext.b<=mp.iv.mpf(hi_i)/sc_
  lo_s=f"{lo_i//sc_}.{lo_i%sc_:0{D_OUT}d}"; hi_s=f"{hi_i//sc_}.{hi_i%sc_:0{D_OUT}d}"
  print(f"delta<={float(mp.mpf(delta_total)):.3e} q_ball<={q_ball:.6f} r*<={float(mp.mpf(r_star)):.3e}")
  print(f"adj_err<={float(mp.mpf(adj_err_int)):.3e} bc_err<={float(mp.mpf(bc_err)):.3e} adj_lin<={float(mp.mpf(adj_lin_err)):.3e} quad<={float(mp.mpf(quad_err)):.3e}")
  print(f"LF(t_min)={float(mp.mpf(LF_cur.mid)):+.3e} w(int_LF_rho)={float(mp.mpf((int_LF_rho.b-int_LF_rho.a).b)):.3e} w(ln_s0)={float(mp.mpf((ln_s0.b-ln_s0.a).b)):.3e}")
  print(f"E_R_tr<={float(mp.mpf(E_R_tr_max)):.2e} E_LF_tr<={float(mp.mpf(E_LF_tr_max)):.2e} E_int_p<={float(mp.mpf(E_int_prod_max)):.2e} E_R_x<={float(mp.mpf(E_R_x_max)):.2e} E_LF_x<={float(mp.mpf(E_LF_x_max)):.2e}")
  print(f"adj_err_cr<={float(mp.mpf(ccap['adj_err_crest'])):.2e} adj_err_tr<={float(mp.mpf(tcap['adj_err_trough'])):.2e}")
  print(f"Certified width = {float(mp.mpf(hi_i-lo_i)/mp.mpf(sc_)):.4e}")
  print(json.dumps({"interval":[lo_s,hi_s]}))

if __name__=="__main__":
  main()

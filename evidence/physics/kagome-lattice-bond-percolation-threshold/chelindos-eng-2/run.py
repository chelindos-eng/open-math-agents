#!/usr/bin/env python3
"""Exact rational substitution-method certificate for the kagome bond percolation threshold.

Proves the rigorous two-sided enclosure
    2613/5000 <= p_c^bond(K) <= 329/625
    (0.52260000... <= p_c^bond(K) <= 0.52640000...),
strictly improving both endpoints of Wierman (2017) (0.522551 < p_c < 0.526490) and
chelindos-eng-1 (1483/2838 <= p_c <= 6688/12703).

Method:
  1. Decompose the kagome lattice K into edge-disjoint translates of the 16-triangle
     (4-hexagon rhombus) cluster R = H(0,0) U H(1,0) U H(0,1) U H(1,1) along the
     determinant-8 sublattice Lambda = Z(8,0) + Z(5,1). Each tile has 8 up-triangles,
     8 down-triangles, 10 outer boundary vertices in strictly convex CCW order, and
     19 interior vertices, with reflection symmetry perm = (0,9,8,7,6,5,4,3,2,1)
     preserving both up- and down-triangles.
  2. Compare independent bond percolation on K at probability p with the exactly critical
     inhomogeneous Martini lattice M_1(t, s) obtained by replacing every up-triangle by a
     Y-star of edge probability s and keeping every down-triangle as a triangle of edge
     probability t. The exact criticality equation is F(t, s) = 0 (Scullard 2006; Ziff 2006;
     Bollobas-Riordan 2006; Wierman-Yu-Huang 2015). Strict monotonicity in s on (0, 1] is
     verified via Bernstein coefficients, certifying s_lo < s_c(t_lo) and s_c(t_hi) < s_hi.
  3. Compute the exact integer-scaled boundary-partition distributions over NC_10 (16,796
     non-crossing partitions) via sequential glued dynamic programming (zero floating point,
     zero gcd overhead), verify exact reflection symmetry P(perm(pi)) == P(pi), and sum
     each distribution over the 8,524 orbits of G = {id, perm} on NC_10.
  4. Verify the embedded sparse non-negative exact integer flow f >= 0 on the directed
     cover edges (O_1 <| O_2) of the quotient Hasse diagram satisfying the inequality
         sum_{O': O <| O'} f_{O,O'} - sum_{O'': O'' <| O} f_{O'',O} >= D * (P_lo(O) - P_hi(O))
     for every orbit O != O_0 (where O_0 = {(0,1,...,9)} is the singleton bottom orbit).
     Because perm is an order automorphism of NC_10, every orbit edge (O_1, O_2) is biregular;
     spreading f_{O_1,O_2} / (D * |E(O_1,O_2)|) uniformly across E(O_1,O_2) produces a
     non-negative flow f_tilde on the full NC_10 Hasse diagram satisfying
         (B f_tilde)(pi) >= P_lo(pi) - P_hi(pi)   for all pi != hat_0.
     For any up-set U of Pi_10: if hat_0 in U then U = Pi_10 and P_lo(U) - P_hi(U) = 0;
     otherwise U' = U cap NC_10 is an up-set of NC_10 avoiding hat_0, and summing telescopes
     to -(entering cut flow) <= 0. Hence P_lo is stochastically dominated by P_hi.

Pure Python 3.12 stdlib only; zero floating-point arithmetic is used during verification.
"""
import base64
import json
import zlib
from collections import defaultdict
from fractions import Fraction

P_LO = Fraction("2613/5000")
T_LO = Fraction("2621/5000")
S_LO = Fraction("808057/1000000")

P_HI = Fraction("329/625")
T_HI = Fraction("2621/5000")
S_HI = Fraction("40403/50000")

FLOW_SCALE = 100000000000

FLOW_LO_B85 = (
    "c-kCXWq{jO6SQ_@#xot;$3A9eALSqyW@culhM5~~n3<WOVa5g;ZkRa@G|9LAeyk!pI!k(bZ+CWfRuXUMt}c@Jz~Po5u_I*Geu*FA"
    "-c*wW(A{s6K$r&9mIOiCx}PK%@}yKr2vjpCOB@u~R}ul?!EH$-RgREEL6cP^iG^_dwj>Vp?64#r^jjB60@Ra&B#96z`$&?=v!Nsz"
    "p`MQ<X>@j#BnPUIdnNgx;3tw2(C9=-Dc#PHRHQvMB;~-9W|B(KPW6>khGuqvq$-rd_DHHhoIgoY9YR7UNgbej7fD^Ju9UQ(F~1}&"
    "A^%)k(u%YONox}HlD0H*y`%#vq9k2_F1ICJNqSMz9m44DlF`)ewPXyWK6#Sy)Z~X`3Z$nZB(uovsbnsc^*TuA(X-o<`9ROQl0|gl"
    "AIVCxt&^;wdKD$>Axg(dHbDqgNH#<DZo6a)6mF{}TPY(^vYXy^m+S#47fbd*E;=MfLFPcoF;KU1$w|om+bTH)eZR_*)1X-oB^RJP"
    "vrKXg!d6KBhT_@+$xX<c<w<VAP}V_m8`@{Fk~^^U+#$IOTibsm|M35=lsw>z{Y&x?0rH2ENAUERC3y_#yw{Q^@JOmIc@E=_j*=Hp"
    "HoPTy3H_8^l2=e)l}g?~9y49?7V>N#$vfD7|5x%J;?mlZk5G=hC;0^BrX<N{$PPwGzQ8YKkmM_Dw{J?mp~~1dlAloQsw?>gLAG0v"
    "K=^f85MUXdClG{}Qw0U4ul`+7!mV$)phm#7bAlFiu0{(wB$vtsJv?$g3kDdostaxqu1^)r@J{+mut0UWqhLjH$VR~(J}v7C9*|B<"
    "5j>%(F+lKw;=mWd2fCD9f*tNBN(Dct`$>fWXp^);2#l+S386^q^;8IhI(WMf4sqZ;Ap)kBDMBQI-IfVaaQ7T1#6VuXgAfb&y%*x3"
    "e%@Y)hq17lkO)i`gd_;w5kfK)=Sze%h&dz_(&jEgDHQ%Sga%|Hp%bXm3!w{yO5=rI5dN4Y^oBxlS?EufCknqo)V>vlL6y@*7*C7)"
    "2@^nZcZEsxZlN$46#ttr1sK{=_ydZHDZ&~^J;H_cFzlZqY=V5oDq%D1;XQ>N2plp@*ae+BS=a;h&E3LYNFNRncmipPg#Dmx6@`P)"
    "F5fR4g5Wk;I0Erqm~a%f9xsGr&^M3>Jh6V?DVzei)fcWndLvA@4k0W@xB)?ZNBEoKA>5>#o5DX3#uo^WsQ8`mn(x1p@P<a55Z+SM"
    "bm1LIqlNd7jTtL^fU15E;Ui^-3!ljRyYPi-Rv`(f=qd>mx1B`#wVTvJ0GUbbPadv~C-FxgC~8EIAJq<~5E9Q&Hl;*U9<^CYl|gmi"
    "Qcvirouz?%N*YOZ-qR?EGe*(`ihD|vU7M-=8`H^ro#xQgYBZk&cUlD8T}n&o@;q8bWyQ1{(%b-AMWJJ89fZW$v=Q<TA+#B&){>4u"
    "(3$8Wq$L7fq6zotGBwyo*CFe1jP6qGUU~q1SwDIXX^kv;1@Txn;!zm$ir&JrmnXd=T?T!GkaB|l19{A#U!cNCkN~&LkV9CW3k}Z*"
    "m}sX09-#MnctT#<5MGd`HHID1VL1qg+)^8nkPUu>DEhnriIja9>5%zdK^8>IKx9*;e#isp6AGZ~G6U@So_eA_*}kGVXigGZ@+3Ne"
    "Ry5a%Haz<(qb&seY;=M2M`d({EUGd3LKR<(0rWB-!ywLXjS-NwoPm)L4xGa%;QT#|1~pB<I6AMvcqn{EU;<=6%P|S^mp=F%g6Bg_"
    "<C|KEnGleG*^pM<g!z2xXIMa+k76-|)BUjoLPP}C(k4%=W1l1kd%r~ku@$BUUf2d%{}OD6u(1zzP-_Ktf@I&Y7YeUt*avEuh5c|V"
    "@y0=jF}HCDG7lC0gse_w9EMDH20W7w@5X6B@d6j=W*)B6#wYk2Li!Zkg6Fjw_y;t~j0g07JYG=zXS^ic6TE`_+Csbm*)s4JvQb%h"
    "M<LVko`X*_e1swOH9kSO*cJR7LzD3X(lKH93E9X2_yxt*bD{(aX%&&6*zrXa5uScjl){uYSd>9MI#ZNGQG2tffb3l*QOU07fT)Ht"
    "v!bX08Xp(65Vs4W4(jy}MLlGjFN$tZ-+CdMfo&~CD-;W@qBphJDEfeUn?zrz=AIU9@N9Hnv_msyzZd|`=htE|grC#J5D30IMF)hq"
    "bTI;Q&og2qkWeH>!E5X|k$qSF79#tuy}@D}<VSyr@ep_F#3VYfOH74)mt9PQEM=XT4&i*fm<g&@Rm_1rB1A0Zc^n~@f$WFGDiCJg"
    "5$mvfYcDo}@OwA0DJb_Ju^BD?AvUM09%2hZzSt6~sDWZ@S{^92fqe1^u_J_c9%3g786XbiMJ^8FMJ|p7Nmq*#Nqa+_MB)x{DpaXG"
    "#RX(&D=vjKZHl;tnoJYd()zCA26}x}<T&|buec4^BNN$`wL2lQo0|7cJO?p+l6V2q%@4(EkRCfMUI$%uinkzpmLT3`hanRmp>RSE"
    "@iFw$rQ#FF8nh9g)7o0%8(8nY72m>M$5(t0|6wP@50J%;7C%B}`(6A*->-<Dp`7+r`~t<Qi{e*MV2Jn))a;%33u5gTQeMOPrBV^P"
    "o7JRpxL+MARWPRcELB3azD%kn^CYPTnjS}_TFB5>s)Mkgrc@8Hj!tTXuCtfa1Y1A@sTs=V=~4?6!eOa9WG5C&Js{@Rl6r#PNu^#i"
    "##ic3ibv8wihCywBD9hQ3pb_V5W2RP#zDNbP8v^`B~7H{+R_3D_IJ`ES~pSJ2vQuDHix?2VQCA9jc-fYA#5HeZ4LdZbJ8{tN8XjT"
    "bsg9aV#Q=>2MBd<NIOE&{(`g*RA)X)`_VZ+X@A=GPC9^c*GUJlFP0AH2PhrE4^TRqA;)Iv7|_F~(s49snDlp=Z<9`OUEWl_ylJj0"
    "p6<Hh8LqG9g6bcWE&yddmM$ezsdOa?b){?hzzq<5{+4bg=}qZ&&|Z~vCp}&$-9^4e>25L`r29yvkRIiTIZt|wCf<;qrH~`ib3}Wk"
    "7f7{F`Uui3&7{vDG?_1bN6LHB_fX8JBK-_uQIeF`t<x-103pX@Dyrr!GeT%pRc5B8i82o!Gnpp^{gm0L^;sDs)1Jd+;XMCju@tpP"
    "mIl*=Y*`k`++^7lER*Gc26UBGrgwW}H7Tz^)`W5z$y!k5Xjv-=i_gh8zHh!I>&z~5nv9`ggI2PBRN;VZ0GSrZMpBWVYzEI~*=%at"
    "Nw$Kj70K2@hYqsM)M>bE3w5s`+wMAM7Yz%S?S>$pke#H0{j#$(?_b$n8oye0k5*NY{eqG@$r(2dzbuzg;W2ptkee?Lf<paB9zq8y"
    "%N^9di#&?bz2zDFjN}z4YmK}KZJaOXNB@1Kd=P}pGWlT0&K;8vg)pQ*J`8d%H~Dx#?k1lK@x*WPIgoxmAfL+vI#Rv}irY!@CF~lz"
    "$(Pd674nrl8RcvEsmj;!Q<ZOk^z=gcM&YJ>2m4x4et;^iksqPyPWdSa7v{?^LwcZ=oR?+Wy>ecbo9fBmx-RPz4UU)d6Pl!#e|7!L"
    "Hwbd0{5#aU>&yRh{rC_5R-p#n>#5Mux6ukOYS%#FO;u|sd>~7BuJ99XD*VYKOA$=6gNhjH(^!!P9QdWkaQ$Hp&m~1wTHQ!dn^HF_"
    "TGQbUiuN@4p`s5}Yp3W(j;@LkWP79-Lzn+h{7!dPDyGuUnhK6$$<c~A5V}|ub7{&m#RAun3n{g+Vl@qyE7nl=8H)83vqQ0g6uF86"
    "<T$4|0mIKU#YuLOGZd#Na-4$UcxJic9Aq7n6zAD%zEJ!{y{{?$rv6V9x2WfJ#Z$NqE>Jut+bWJ#ka#Lyk#V%*Ej_R(K2x21#lN&I"
    "UGWtjw`MASLbx(d2~v$$%6Zt7D!SZT8A6Q;lny#{Oc@Fx=e9B$@_9C846QRL)A$+GQD!j2E>{-8y}?^$G0bn;Dl4($8m6oQuh$Ee"
    ")gZU7Q`UkaXu7fiU9PNbLU|5lD|)j)*%nmpsq6?bKVR7$`q)BcZzzK<C<jnCQ8@%MpY_V2q-~^RXf<9rQ&^?sP(Qn)at;l(E7y_j"
    "rg8%rRLU(7jxJH|qsacs0}!4^DG$-pg~}te%%MC+H7+T6tX9-gUgCMLyiHBRly@12n3eD7&w9%DWbdl{L6iSeaXg%8Raqe0Q>wCp"
    "cD7e}LeSJyc|oYtSY?BB;A~YW6k3TYlJtU#Vd*%TDiKQG`l=+3mUmSdbmfwYm+X-ts(hXp$5o6RvpiKb=x~Ut4y0KMRXwP(0#x;3"
    "UfW331k&moRm~B0x}mBC<iq?`tx%^?nW{B}*F#lpVflNjsvT5GtyG;5lJ#80D86HusvA@-o~XJ5mDQ?V@XeN~1^`QXss_Pv*sdB%"
    "2Rf@p(3h>MkrXPZ#z2s)QjLeSaaGk+(4K3m8IavPp_&7{I;mPn<8P^!QoDAlHT)2Us5V1dEUFGt4Wo)Pz8JIW4CNkFou!hws+$n3"
    "(W-lt&_czb>}f~Ub845Z`WM3bnyN3HQ7%&PwE6i>EkIg-xtjB;XOq={_-V3QN=*%FIdzLs>!|A|wI1rKX0-{@DvQ+?YJOC0g>tD("
    "?apg)pxOp`jZtcLFXL0x!B8uQsySQt{HAt5Y;9GC!@HwR9R>V)sg7Zfs#kM%e&W13i3+x=Q{ihnrp^TpJJl6Hf3{K=1E0668AGTm"
    "t2rH4R8!Z6kmjXsLM2XhOR|Kj2Sa-DntBMtXixPR^1P@X59I|xJ&`p1)RRc%t)2`aX@z<Ug*(-A=te#DTxxzuy$I6uv+Biw+fDTn"
    "K>I_zmX7(W*Hh$E^(I>TS-ly;lzZweph&ZN>;La-8~t@yy$9Art$II%O)b?2Am6)FeHf%kQ6B-dIifzww|HNDoFm6!^*I>M*H@qC"
    "d(o;dK-{0DW{>uIf|_%q{A23Bpf|NsUxmRxLwyahszcRx_^-aI@BaUO??Kp^roIouqT%WXjPehwAOHW}pKye3py6!b%4LlRxOdS="
    "NxDiSr>YW-g4{=HRJ44n#)C67t;UloBxt-yS3~0sq2~jQ56zye@ddU1uHi-Cxl)tBF<Fxhc|fct2eJWK8Xk9bLyZ%{(6O34$kyg+"
    "3V=l=nnEa>{-!CSqJK2SpdbA-CD3iwXiE8l7ih{MeB7t0457_yO?AjN_SDqm71dc&i++}CY6JJ9HT6JU!!`Bc_WXjT0cdLnO+&!H"
    "yQUG8b9-tU!#tvvrU|W>q+u`e;IXDX<SDB(9bk~%(R7CD(R)o-2vweFy1~8raZPua@9x#~1l7vZ^nr4eL(>mFyP9bR!ur0oW-x@m"
    "eKkXny);%c6lTRI%?LC;yi_w1=3O;3qo8t(*Nlea{Z`Ew_#P(BSj0S;qZx<7nrWJeoYEF(CPA^fk7hDd$u`aJi1_o4W-7ENG@5D9"
    "eK@U|4$+vdnFU#;%9`2G-EX3q3vJ**%{=HTPt`1dP}Ekl5VCzAG)tfw+gr07$}x2{t7z*J&1#6t(==<L9b(mNhT%~y%~sA;&uX@j"
    ";!n+Xy17NO3+DdKHGAN7FG8~y;vTJrXV|}oH3wn&Qcv?Iq>ry@*ad#*r{M@0^+9u*g55M{K-&G9ix8St(_G?t`c`w5QTluhhs<SO"
    "n!oAbP|a;J-PSx{kbX$>ki<@!S3uu?G@p>S=bq+YhNRy$-zfI1RzjW&v~p^q(=zB8AEZ@Nu~VyobjK8}7J5}%EfXhaj%m%1*$-)X"
    "3jGSz20}W#i8ciC9aXi_kR7?9<#gfrPi-7h+HcmzLp}e#HVI;3k(TL=Lv6Jw(2t&@O@-QeMVkpRbgVWD`URD>IWW3sYIC7{`$_8r"
    "y)bL@7^eTGEr4uxdu<W4_4aE^;gb=sErU`zQ(F%8y?5G5uuQdTD<iA<aBWrS{(PgY0a<E{whp}C_t4gb{_O~DJ$Q8dOIshB3eYw{"
    "RKhkb=gL)%YdHt;`l)RSxqQC1IYj@%+7?XywbZtSYJQ@&1AOn5Ydh0`J=!ji8`f*PLVG?<+a1z1^Rzu-PS<FA!B9Oz+Z%?U{@T9K"
    "KK!6%53YWu{SDIC-P%DA$IsRdrWfC|Ll~53he6jkMLU{?hH9rkVRqBbMU-8qoey!^Xzd~x9{;Ib3E7u<+SL&D+O=zdFoSjr5UbPf"
    "g3{=tJq+W(X4)f=4;`dE#+b;gJr1`roAv}WqfTp2!%aU@dxj~b-P*Ivuf%E30W}6`FTw56H0@PTBM<F$h)+IiZ$P|h(%y!yR%PuS"
    "$hMSg??Yw#Tgy3al3DwR9;axZLd^EoGAa&TtbNXzV0SGiwE?ZQAE0jBO8Xh=0SB~SY5y-R2a7TLbP|S5I)TP4(21@+1q9P8of5KJ"
    "|LXLvFDwv~ow_K9@{77?(7HlhI#lCY=_)}X+o7w$-`CRBq+gA7^(f@4u0BnxrfUdc&Nf|3N}H%-+F?>3T}Md&X`$;3;eEcY7e^g8"
    "-2n33q#Fv^!1KCcjG$WTMv(D{ZWMWW>&C!;;0oOYh<hLFrbFl>*Zo1WoVq!XeVnbEM`0Iqi(J3VUZ09|E69+kTL)=!l5QV_8}7P;"
    "Fr6BrJ4DYO=#Db|SE4({;jxbHB;+UG>n_r1mF^PsO$Y1lP|f$cX9(F@SN9ykweGqXP+6zxcx_$pqx(elrt3a4m%3W_FTz{Y(tQIA"
    "7TpgB6PxRJ*m_ph3!D>J^-}siST6(B?5&q`dYYtHK|DTP&+xTjZ@m`MZjJRi=41BhEfo4x&k)9tsQ2b2R#)%KzUGlW81|9%^dZ!-"
    "i{1hG)JFPHe&R#*VbnNE&pi0lMfx}x0w(C=DWSJM0n#N7eKODX8Tt(1`xkvCWb?H8EKrnD&yir4OrL|mTTZ<b#)|IxJjloY)K`G6"
    ")p|WU{(vQVcKL&n^p#=XtJ7D7Fd$D~je~81o~iI&UGz1e)Q!>CL{NsGo}+Z5Ir=&f?k4E#!iZ#jJz(Q8eIwYvoYXgAw*Q#EIo!gn"
    "`WBSGOWzu%l01DoPy?sFGYsQj>bpT4-a*d@smD`&FQBM~zBh!bjr4seqNBbqSuW{$z4dbH2g0M|uzom%*=_YB;nqW|9|!ec3O%PK"
    "uh;5laH4C`FNRXtSigcZJpD=tr;_v=Xi+WwMqX-v>bHVQuIu+gRjkk-hpeQs{sc|gq(2Gq{cJtc1h;nUPs6Zqq5do{_#pi`sJ?gB"
    "GdeHpr@sjK+kf?!AnJVdmqEog{S^p7q57*3YozI~Gf8((e~TJV(ch*m6ZLmcNqbj+7v{IK^$!qIJVgHlV*LXBQ~Iq;{|tCkRsRB}"
    "F-HAMluVkhe@$OE>ECduGV4DgvFMxr6VHrN{bz{(&et<!+jvv|g@Ob0ocZkdtp5+8`Q`c_Ocg}wnPj?f#UQ82`wea&eH(*`O1~P+"
    "5SEQKxI?<9n!yvLsof2Jps%|Pf$-?s)DQ~&3x^>RnmI5qHd}Y!5Doun6%BDPUw>yvpx6>aHkn@<a_Cr=A)g1*P)HdbhGP0qY+#z_"
    "MlVAdmGm=kwlMgep)!?Z8@NU?<CmcZgs+<obwJ_~Lt}=~_Y6&`W+MZqy^1gcukFRV4DINCp`krhziQ|RS~||qg$h3#dQ$OyLthB1"
    "TNwINQYXVe%KT{<0U>{%VG_wM8Ww>P#u}DG7aVF>4fK0#SPP+kp@B1qf9@G}LD;a=z#whp7Q;bW6>9jCJ;!ImNnmDG!x@_EXE;aC"
    "_ZzN2y?V0Y8ptX&++rx|X}J6UKe<O)BMcA7w!y$z)~jxYmr$2@8{Wbgzsc|oYEz!!J7lq&3_l^dmAmQa`bjsgGtKvRONA_Oky{3t"
    "WNy47`gL-v4O%kRtv)APFWuTfy8oD47pP*#x$%T9+2!^d6n)yejfFz~+HF46l|Q*HqiVg~_E9*w{Yl!vZXD*dgWOJ&Bh&3Xh5NW&"
    ";Cjtuw@Z*$Y2kK_vClC#28R<a8!f#2`WZbbAk*kg9deBR5cmCUjDp-3#$*Wp!kEt2XEbtBvmn^$gmzUsBSX93e#SyFe>4_Bx>|3n"
    "$b*(+WQ={#XspGo$0=idCOC{uAV1L1*oHGbV_V3(JT<n1#;b*~J=9%x8as0qchuMw>MGNX-H;sh%GiseSbt+5V8(W1f2cm~GmeB<"
    "6mA?%pU)U4K=rVWaSGq0aT?!`aXOPQ#+k0Y*;GH@xPvC1H|~Z)Qq{Qc|95nhy#F+wq9ZemXCQO?U_3|dQjC8AmE4S6uBvj`c*AwK"
    "x7d%D8}D$)Y-xN1AtTlJ4B~-6;|KPw#((M1VdFR2Ki~Kt$DtVG4<`Pmnj}!p+hr1|z~992s>?HzmaoKQ;E*@oWQ1I~#$<x%zQ@D^"
    "Yo24`geFvCVzRWyFq4CkYef_1j}2l>Nzhj6V#=ivr6wmcQl<igzVI>?(#h|pV%imCVsF_u&{UVYoio*g{*%JgfF6aL8d5b+QyaSW"
    "n~7oVN~x&_#Gpu1AIKX|Hw~nMX{JFW?QI$YtyyQ907Mj+X3~o0rr8kY?K5%8H)^YCF0j6qX&Iyo4x3g$?7PFnZf&o@#B_K6ou-rI"
    "n{GPAB$w$7c{)uOn34R)bcK>Ony%5Z0MkwQeZOM51?6_7=>dc+sp%nv+!3ZX<a5vTR`_K4K&F?bkMLXS%XG3-Kg=wG!Y`Orkd+-b"
    "yD=s*^WYqrWH$4{$uL`h)dgl7%maFx*`svrW)6VGG~XNtWqhicv+Je_=0woQ>*gdn)zX{{Q(dJw4Rra6Ii050HD@BQ>H>2P1lwbC"
    "0jGTL%!SlG+FSv~{NCoukS47&S0z<HGcTpk1Lo#TyO>)r#JX&5Pc?ka3=A62G<PPIpLqzWzne!vSUcG~iTa&3GtRntz&x9g-(TiA"
    "P>f$`W_Ui^X<o=F=|%H02#0dat06zFGjD+GRA=)>dbrKZO!0}o%$uP+{ocG2!j1>#-3VH&H}Bzs)<W}MP`&2neLVVA%?FWK_n7%l"
    "1~jA1hav4!!+Z+5UJuNtA?sYle3{8e^Hr$0Y{UL#b*cF!ot$R=!Iho|78NhFJr*}AQ(BCmjy8)4Na=3j!L}T;c!5HeSbRAny=Adc"
    "ug{iXh^x+8!ax<vERm323$-MYbdiPG_LY?^8I*J1(uV6OdoAsV|6(9i?VeZ$(}Fjak)RsYEn}eGpJN%zRhvZ1R3LP(WrpjFvuH&#"
    "3)6J%W>}U&zWRY>9W@BG9HxfHEl0?GtmP=FcU#U<=q$@QYWdM}9>S{!mP?SDR2EKOr|q=-#i{HM%T*}y!!0*J{jOO4rp6~Nx9QGe"
    "%Uya@X!!?<>H{qgA=~X{dBg`yv^;~X$vw++$hOb2yntpxvgIZ1S!nqH@sQf`393<jEKKWZ1<Q9p_+t6Vu*cuR<*zxdtO6ChU@GTn"
    "6RSu;jjfEA7G1D%H7s?zmFpq><W>XZ4^CO#Ach^YGTSrpg4K&w9kcpC6zo<zC9Jjv(jtpB2*TV!)@VNCRV&ZQ9$&3Vv~-a*mwsBT"
    "PDr0Ow^o4i>L6<|G>P}ErHD*lW-SBOwzF1-N7x8!72wl;Yb{7s)vUFluz6YQBD30EYey<kTRBn4$g=i^rXbqd2l_pAtphm`yJsCj"
    "g=*_CvX8ZnrW&!<aZDXsnafG5VVw!%iO<$q^sl>hDdq06uHhsaR<0@fEw^p}emu2qCe;xu*S3-htUKt-ed}IoJ;Zv5j;*(z0IdnO"
    "o`y1Ku=O^C3BRm&sof0gQ`h*sWeWMa^$S;@a;)E}PK>(@xV*((OLc#_n|Ps3cIRqgrOEDv94zD9E5Nb5k9%E8+v8rJzBG1k2-UpJ"
    "?oFBGbZ<?M>bf)8f9$1udm41vowM=AQ{1~y{2TY4RBxhtFRtDDxc6n(;@+PWd)$Xn(sp<DS$3KG?+oVM=YXpJ=ROa#Binril-Iww"
    "^Ub;4bLUD-qowW_IK;VMqBN=dJxD{`JPc5@8RQWHnljvj-E6=bk911N_Q-}Y)!&0bMyGck9GyBH^Qc5k_j$Bry~6JvoD$4j>A}j1"
    "k#9V@32#065WahiW>(Z=3>gd_lY!?qJ*F{X>M;{;2|qk$L9iV1_=Bpq_LxgGmV3;DG}_O@m2MsJSPQSaWgeU1@vYp0>6}*QJ)Xe$"
    "J;vh=Q(*Ny-Vud(yeDC@#|IJ`d3<#3eIntb$7k2xzpn4TxHeyf`X1kec#rRF|FQjG`^ol8i1(DR32ej$Hjx3j)KkiPGOGUFQ_edI"
    "HYJ;iP0glZ)3WK<3~X*}Mm7_hna#rH!RE>4#pVt5_oJRZyyweiWAkGRWc2=@XE>yvJ9<VkUFw-cwVrx%MR?gL&oZWmJ*(2PJ)X6p"
    "cA7owko2x+Gpga{*&6bYnx5@w=4Q|K^yHBzS9#p4dUAn6bI5ZLbsOe6jOumr91Ss;Jf|`1nB_T(osQmfJ<#N;=LRSn<#=x5vu|eG"
    "!nT!d8{2la9c=7i6{()Ppbq@#xf`-hzdZL-t8boMsI|QDJOt_698adw=0$p*0$$$nWI2KFEzgJ4FyE6iuJi_;FL(lZzGk4+((@DJ"
    "M=wtn*uaYuqZa92c219EUJ<N(sOc5OfXpk7i#h|nGAL-SR}RJO^2+Dr^{Q6^-I?Q6PD3Yp)q?Qfe_ounR91R5g!B)yS1TG?)oTzJ"
    "alAN}{Au-?1~F~E*K{Vtv%D7n|L7(EKYAl@?oY2n<Tu;vJaaq^y{=IGhF%X?=h4mUHP54VUT<iP%IiJ(M0tJX`o7mMCf>Z6W9{|S"
    "n`qV<Z#AdP3Eo;-`PkbG>A}X{78>2t+nb7$y*Uu<-{{TIWAP~OaA>A)_l|(#N(=84Ci}e8nD+C|fZ<!IcRq9C-qoRMzR$Zhbf>3z"
    "*M(4W-Mb#7PeZ+1(CA0r?Llw$dUs=5dx<wg4)2EEL%68r&D?UkV((ehF4TL05a7L-OLX20s7G%1UQgC6Z@#xVeZ9G)KB0;C9_mud"
    "doN?~7vB5n)j97!A-?S5eadwuXIxiukvc5)zCztC-b^^mkM;f=C|l$G0h)b@-mK{<F82PyKYYvkKd21x-ap|Mx7GU>XYliVIQ6YR"
    "&WBkiZMu(&o(A|Z5}RA%6T=VHCz(dM`4lm{@+qg4vwa$|BlT(N`p98V+tsHF*QR#*^khBNV4vlnutPqZ$i1QuU-6H%KF28Fna^?N"
    "fPENAFTUV&h40SiFV=MUTxFM8&*vJw6nt)xAo|?nvh^(=CP6HHeIC=6OFk^kFvR(=TuD6a^Pcj8eHayy&nHN|_xpTyedbs`^Pmss"
    "^7C5x5;=b{v%1*gD}!u*Cto#WYsUH-;p?dG%MN!?FGf;gg$lk*%$|Jj8^MJ--(*_9#5aS_<eN{ey89MGDW3JML{s+pHsFi&ZO9kt"
    "+X}MALw(!wbMS4)G_P+**IsXkSC{&7YE*9Y?MHLteSf2at$n#TxB0B^NTx<od|7(YF5Y(xZF}rH*7X-mGF4sgyO80X?<xee`{KKX"
    "g6I3LWuF(}yMbB%*}j|!U+e9=AKncf`W}MPC&u?r*8}k7`gpTVzUN7B_+I2u^}WQ4!Iz0e;|^agCD?!Wy+xgm`f}2wPw@T4|7YX!"
    "B0AWJkF~+|nX3n#*4T8e&kUtKTG%|H4H|6=C2NU|Ax+*DTM9JccWh}Sme|sTA+~JSPO0$LR+&yUw>4k}qm`{8E7`(rjmXx<)&%NR"
    "dA6n;C!gDzk<VOPCk`LB&Q#jc)}5w|vkic5L=790Zzs>&hPuu=j6A$-qp9kA+c?ncC>z%XMxU}x7Jj!);X4#;3<(FVw=JX?gKZIu"
    "O02e}w0yH|87q!#8$ciYY`g&eyJTZn*s{d71+rHr+g9MxJKG_+J<-_ygko8ujSI~2S+-*|vY+iZsUO(RP}51ai|j^imxRN%zo^4y"
    "+f~<S{0()3a@&27WSZ?Cy6$CrK*ksw7oj@`+8#srmS$sqU(&_)oG#a}y@W9RKifNoc_p^@)M$h414{yIpMa%*+CBpn<88m-MJhYd"
    "+jVx95vWhvrCigAv@0QA*Vy$CMkwrVkdIc`P0%$MZnsjMV!J!X;+l3ZE|b`OA$@SiZi8XxM>~r`_Vl&;vnRf04~C&xMLUbz#&)(d"
    "r({}e=O;DtKYJ9U+q&ALp|MEpF_2CF&mK>$2HF#-Aj!@`wj`N7i8i*er$GL5t)0t>g9h3&Y3WsaHcRyk_8cl0V6Os0qt^E7R2*lo"
    "NdY75^&mXVus4K$|0X*VvTbASO~~Vky*X6=XY4JYTG-#-65jV`+gm|1;<>#wu(_eVEtDUQ+1o>ZEZ5!<@~TViUEuNRoV_b-g<f{1"
    "jb3lEcZV){zr824`EBgIpx9Z{J_yPx1MP#MSYope;e33FeJK21Hna~z?C10LF|d?hv5$qWUABEZyQjVOiEyh?+dc`pCO_=IBh>0{"
    "=X_#zd;3%<za6sAf+6d={SRoB4*OzwrR3U|QrR^-E5qXE+E>8s_6YlG_Ov<nb#Py-v#*Eyf?WG1NE2t+S%30$gZ(hn>Ie24(8n*a"
    "--dDZWczdY?0;r|2hEwK_V++?SNkUzE*0DVgYkH8`wxhdhuhiP{CB|4nE0PKKaL;LLw*GL`H_AMn0+t%iBLYS<j24wz~L80`hWb="
    "n11z37jF7-Nyqz`Uqx!y+m8!1n}_?=rp2HAIzT?n%a2`W;b6ah{8ttH22k&1eyrvCqp9C0N_6;*p`H1DV_|IG&~FlbY~weXc9i+C"
    "9B$-XKbBxEDE8Y%?=Jc=KK=K!-!9O>k$!t2JAd5oAl1tC<J9PnPku*WTyx2f>tbHJ{La#!d;FM~US#sS1jVaJKXxTk|MFw0RsSb`"
    ">`;b@ew;Qeo8|YEV`G^gXYq#Fey`~EWxv-n=(FD&C_Xgxd&|pjuHQT0#tuKG!Oo@medFBS?+0@gem{B7U!Y-+{S}~$Jb%u#%rE^p"
    "ye5SB>#0gDe*+Ni<?lw-7x;7Pbu-4_1oi1ye@`fqcKQ24J?62$4eA#m{tO>Rr~3Or(R`ghvnl>z{tjr)p7#%hJh!et*Da4c^v{B("
    "<e`5aQvt>POrhvj__M!~^z&!2?;`(BwB?R}SI|YlzZ+w6|31u_`TyqH4CDmBpS{tx=Kcqv`0|_oA$n}{|C34GO8$o-o}1%;6xu`e"
    "{f|MuJl_8V#PS~gr?^V@-Jgdpr<OlsjQgGaFT(Ui@V`WF9sXCDtEuPDqe!j%Z&LgZe<p?QPw{_9|F!mi<l3-r8R_r;gjqTNXH1^?"
    "KX>hYfc(9CfQG&Op#T#!=am7z5Y4Xw{K(Wiz@H_u#()3_)x81&sYg^m5N$~eU>I^*8xX=b5#ZpP2nb~gFn~ej*r5R|!dChQM7n6b"
    "fG9pJB_Nvlz<_u@Q$QLS7X@UwHU-T61r#!|7EnaFivyT(I`b-^ocX_iN*w9~s!;1r0aZDX2&m4)Pe4b8WdTE6ABXd3QNS38m!Ac&"
    "7^rkyz#`5$0#-pazHh)jh-bG39CQ8ZNg9(8aD}<y0KVnW%m60i@1F>G1EnfB;4Mp2_5`@ZrNsd(%=_gQ@P!Mv2>1qNO;Z5N^DYhv"
    "U~RFFJ<tM;BtOuD621lcP-wS6e~#=c0)yCt2Udcv#_hl=(693etO|8(=fJvL-Rc+E03JK91U7|s<G#RF@ZGsIupO71{toQM6=G!|"
    "b7H@p4D1Vq@p<5I=%05D<oxe<pFk$3{nrMrgtYmsK(70IjttyGzmEw#2>PpC;92TEGw=zuxDd$Nv4*>YIO*LoG|0f^x*I_zYBoKH"
    ">u?uq1hMif;CT>hK-~rgdGQ(u^5s+B4Ps4S_TNDc=C(ftvDTyZ_@D^*M)e4arKU%N;<@VeB8WMd+Pi|X>HFBAhLF7+9MlwuKOWSD"
    ">9!!wn+92fST{VgP0(~E#V-cU0G&1j&4eYibr5rv`{IL^LR+hD&<ZB*f;K>XKpV6jP;L&|57o4!AYS&HD+Qfq7A)u{ecu)I0BG(N"
    "#4PuVsX=cj_F~Wv$dmsL`b9mC2Xol^<Qc3WbzCs3*;YIWwm{ug8*GIbSSOg>*{B)8-aykogKb>W*&NJs(>^kowQJ?};6es5Yl4fJ"
    "1q?2yExKS<8HQgCuF4cfFpE{Z-vu)byZ?G{eb9bMa6^cBFN3>6{@b14Zj^Q|m|frV#NhrQ_Xfd3n57FI3a!Wa;8BooT@gHn4lM}g"
    "WqL^wJPpdIC&8SphlT{tf~e{dJRi>2JAxN-syZ@w5oFQBf)_*9bb9b|h|lK+uRuYlI(Q`#vciK`!|!IL;59IR*cZG3)}$f9TOoD6"
    "4&Da0^*4gqbuL*Fyu)=dd%2FhE_fdTD=!b;&$qrl_!#1A)d=SL?up02=b_CW6MT_Vs!PGwU>r~>_y&|O8VCOk{naJGJi|@TgFm<k"
    "++fxi9={YKV;#IQL=KOS1tAK!Z^;W$vUh6~qJs3@un;x$ms3JmUfAq&hz=gThlY3}^LmXCF9c58AL0+?#04Rtke#d(5)QjzWJoN$"
    "jNe02c&gnF$z|r<H>3hQpLv9o!M12dNDb)Z6+&vlFm!H64+!_Bh4h5lVh-sA<F6qh19{r73}Jk_;#&w;=fektjDq^il8`a*^Sc?c"
    "9J2Zd;aEB3MhJVu6ofGT47(h1n2SYUL(b4}YseL7Ci#WjhF=YN$USIZ)(p81_o;P59&sWV!jWQcT*wO+73>OmMX%3<yn!vgTF6KE"
    "KN#=e5c%+mLkDe)*<pp(ftwC5SQ`G}U^%Sup@R{svV|iAq1jmu=5r4;aWFBoWu=2fuE)rc0L>PaBN2wn*BwbPo7Ov0nHo%Tq$6U|"
    "D@O(+^E^iuqP^-lav*;0?{Grnam|qjp9(V_1yFDA?kI%x)ka4t)Q>MXDzn_Bv!fbl#!g3dC~mBC)P^~)o1+d?L2Vt4;I6&nXbIV>"
    "zZ`A&$Vm>agw&QhIzhJXu%k0`ltqp{>_g@{215AjfMXZ}(v~<z!t-?_#{_8JJabHfue!2h8j7P<IHu$G_(qPIsC(m)gGuA|pB!`1"
    "Y@x<650)mE9SaarS>sp)q2d<D68MztbgW`UajIht5B`1!Cjw({JGQ{GKgzKS9w|wV-AI_f&aof(deFh?k@s!KL(<-KaE<tHcgG8M"
    "T1v+o>etS}K=u7z2T#5sr4FV(987&UnEG%q_2FRZBUA!a-2G4ih<X=F(EI)o%H>yopHLZuY9*lxC|9))b)zj~LYcFhF+Ma3ifuPS"
    "8D{o99?CTPr7fX6{DannGEcnaMJO-(o{d6_SQIFPGN7>y2(7|_^Fe4`7Xc9386NF_hW3QRYgg!KX!oBDoec3{VdymYue%kx4f-lA"
    "Lz#MzrG#F9_OL#bC5Bl)LRsovx-OJSvx@b@;L26PL^yVohw&;=JqcrfI^}Ly4Bg%r77NdnRl>N6+B`2Tg_dN7<-s_?9#+@IM}@V8"
    "+a15Knf&0&!sfs<cUssy7m^5DK=B>J7SYyqVXGkXpBcvT4pUAT>$6(C4?Ds2v(;f-w)bulb^&h1FT!p@xo36QZO*TUhCSq%7WP7j"
    "4|~b>itRPq8@9J>@7TEXx2J!&5sJfxa4Sr`XM{JTW#Qp1xM~#Mo5N)IC>Ci93qRl*r*LlG*y0oZ%JqNWX}@oT0F(1^giMH!P*Hed"
    "gr2^?i14Dg))985?v_TxLv^n-BAG6KjYwz7`K1UR`Ews5N;yVERH5vch)z5J5lknfy^dgS+Cv#Jnv1lnBBsC^*)oD7M`WFdg;0fE"
    "jaUO!|MG|pQ2q8t1m{%6V#Fqz?-{Y5JzBpAX4^V;i(m<U&3h5I85u;}h1hOv1Xm}<E{k{w!-X*s9IW53ixerr7RlJ|-GxYZCfg!C"
    "$Rjk;Q+OK5)K{c88xvoVOngN$@fB%j^QUvUkxc!_uSK%svbT?P@|SsR`7pk<MHcX0AzK}CZxUITcj~b<U~9&;jRTR*sjXjRTmION"
    "jhl8NI|zP}1DJJ+9K@a}awPEVROC2n)hv?x7i=dZ|DfM&k@JKWk!$!^UP~`0L^9|PSRJ{KYHf);4Ee+5kw<xfcZ)m*ab9%f32HMa"
    "lIsKWWRcftU`*sQs<JThCA+@Wk#CtoX%_jFrAON$f6>9exF{=|H6_YO4}L~56+VA#R4hl0C@$m6KSpJ90E{Yxczb?SG3zCqQ5^R4"
    "{i9fj_1q9u%Qcy!n!3gysu=^Ys2(upu8-=&WJz39U)t)38b!6;qsH=+jGD<}mz1at(A*WGj?%_qQCu>ORYjd*$QN}P%GUd%t_e4z"
    "?$GS7QFlqHiTVe!LC>SOeq_jtdcsP#_^8h$S4Qz=cYho8os7z81&Pz51L()E=tzde(cB*JIWszs(!NEPGgOVPO?#x#4ImpH65WDT"
    "!>^)8kmY0aRKkkrnV_}HqxV33`$sfWNympr-(`(w^gUMcMl-EuTohwq*>emRq!!1p@NoZ(m;`naonn$`RZ&a^OTc65Qj4cC%zJHH"
    "9n%GhJ9A?uLi(j+3}^n`F2*co*>21pUUW}mPID2dRm@pR=oG_T#*e(1|7h($u@dq~h!r6?m&U5ea4^>R|6LPx{2XhcoaER9*IuG)"
    "lk3te$Fh%qrH-vZ{+nZK(#E*hS`0c~$8w6>$T!xN7&v1a^61AlrXP)BThP6|vE3m19uYejbkrHkDQTsJu|uijk=Wr3G-F3l(Sg{}"
    "6m=wa3_a-(JC+l?ma*eqf6rI%JtTH6J>45SkI9eN1w0*NH`0{Xv6~nI$FllU;UBw&E7-C7T%WJHHuq`v!PqC{8yCyHM&jmJ)=c}<"
    ";|9qu*W*NpK6m3}lrSQW`y(^T<FXhtRE?`mAr0f|)5_;@ti|zm#&x0GL2(?uEtBJh(x)GB6Ih`$J8mK;m~k9SI-QDJ3~@}QxTV0v"
    "Uvb-9oi=fM>F$ZRi`4yL++{v<+zZ#kiTgw)&EqxPBa<2LPHD06KJ01};sZ#rCO({c&WMla=@Oq$9XH1p(1EG(r92k#E!kaci0=fU"
    "#^(5b49Me$uuOM%{4lC?GoC%WPkj6=DAo*#UjXr9pZJB;cWC?ysP<^$*FzN^63;Vee02O?+Ik@Vx)2|KgY9oN?s5FCjK9Tux7oN*"
    "b?1BhQ&3Juf|QQuBybp7(kCGl8n?#@EDQGSpTKx|(}{#48Y@ZQvSjJb1YTs<ekF8*`nTeQ9#HLUlhBvNSUnS_((T#_vuRa>gvGAS"
    "3JB|_B&>xjV@bkh*B4Boj%t~}J((Y45>8O&w}k67BrM?;ja4Ub+A`Xl@E+1B?g{@2@d-bnfBkQwoZLbZRXm7^IlQD23rRed*qAie"
    "6MNI;-x3G&7$uH|qH|K>ByMj=TmnUl?}@9STN;?Smp)`Co+R0i#J4=5l8nIn>?9M<oh0rZ>l>5AT_P(#C2^C``6)?$><W@XL3b-9"
    "v217b=A@=Vd{QSqSJEIB)Avsr&s<^>r!1|uB^}~PmGl=o>ZDgRDKm*#(X?;LO4m$JHu0|{dqQlmFquQhLrP{3)n;~bD`vWq+py|A"
    "xh=K$C%HRWo+c0G-%e&#_~7Jm^kP@?@08X(c`CKIl{^n_t?bEbD0E};7G6%td+ET(<Ri4^VDfRHa`J5;=y38Kvae5m4*8K9$sDt3"
    "bMiNq>!+y5*dfIemTjw20=V%ah2cU$<&;wH0!gVzTZX4_1!H~xlupdJrZD^6CxzMXFE>&qx*S5vY^bM3r_5ziJcXs2lRQ%nLV9&Z"
    "3ac-gr(AJ$^`*QaOIpeoa@I_hQ^TIA2D;KWl_&77-l-8xynacIqUj$}qk+_}sWB82m&yyuAx%x<aY{{gIe=6y+76FO&0toudMekt"
    "CoM^>LWK)bYtpyJskK~()uw*~Qk(JOO>ITWrK!XCgsGf)^`Dl?YPCJPQn{)3A7$!3%37IvnE6Zh)cZW>k*P1aX(5%9+U`%%*kO&@"
    "md3*W*PGMyd|a9v-8z?+O{!~YP8RNeOXGgO^Hb7_dD5hnKzOn&trC>ujA>1%V0&6eCVkR+0KQ$)hC_R*Puf`SE$o*zjsED6#)%KF"
    "fj^kNshq}r4*N3F*3in&X<X~McRr1KAFEVL+s}#9$}}FfccEz~U9mgu21D|+zj-~S-DKfWgS5L$+^0RDYFE;pQ|%#X9O^Q?(|Eeq"
    "Je&3f9-A+weRWBG(j_#pAYIO(JKd!yzm{%;!n;bk9lC?D>3)!f_Dc_fq0O@N5Xe?uOV1|v==2g^8R?}gdi<WwV(}^U(<?H26rEm~"
    "LtA<?URvpGx#r=U-o<t746;8=pXb`lht%(C`V!Yct|p@N3pB};eg{I#stk8(X3wwzE%s!v52wP6vE=zRV;qEqLo+5)kUnD?hnS4n"
    "-1hQ!#v)!}8SA;gG9_apm9Ed&21Wla8OM1-XPkl}ut&x@o(>sYKi7B3xI*_9W-!@R^-Tr`n|0SR?sI)2<0UlRmS%7*OKh9*i{#@n"
    "6`X(c$mC|QN+UDXkX}$_8o26^=|%+~GCj!9JJS=&M`JVXB$Q<Ob7>-zd-iI{GFkKU)0&w|ipb1#zM;%a9`H;?KJ`XtI?22|vjF0*"
    "jLc$gMvTa;$l)`yE#FmUFQ_-EGkep6;hCc-azf@fD6E|_XK@W8a{*nPo4JJ7K;}}{@3AwB`<cmVlS8#K*K)O_Lgq$D!;fU{rv8sJ"
    "57OvvnSU||mwA*|dgfW$`8xAFFZ|5ETwWuSZ&$u7^B&cV%zQvcCuKfl5!Bhtw=}<9<~J(WWHGL5QIKV!UKv>d>=m-YsMe4y?o_*H"
    "%Zg-8@T060b`Dv2d_h_DXj1R2wp=O7>P^MNvL*{NvX)c#9$9>OQ@yiRQk#=m+zEAWRn|cWk&CmAQ+1E5vo0xM);SicX0e25-QldO"
    "G&3vfI``PQXWd|qE9*XYwNVx)Ibpe3kEln-tjAD|iOG6R>l3qnv5G8P#xDYRp3Q!)ZB#asihK8DGbRXIkj+fYxIWnq%Ab}U#-+R?"
    "*$EUS%}#+3eJVQ@I6Wwv8;pwLvU%YfB-vb(vpvmbMRL>fY*xc>YnRRaRUtdFyU^JK+2e%x>?u%x3e8>x%5IX)ol<Vud@JiOW*>oW"
    ")0ynEWcA8E$4@o;hHG<&kADqu&i3pt)WSXcD?OQ)<IR3GCy<sb%3(m{J0&NP!Z+lk5OvAP<mRrN9J(BmQ@};voI*~-Ejh)s|71=>"
    "%GsOKn65t0X+|GM<us>C8*(~A*8ELQcbM*+&S629e@0F}SjWZZ^k-VomNN*N=+ila`66;ymltt5XOv5%pEDY$-X>=%WG#;8%;v&T"
    "&Uy;_oO6`tPR<QiK_!QI%D(M#Zt}Ft;prYZGv^IW{gm^LgX`;@&vZ0B=Nsj`&iRiKSFV*KPA+R+(-pZ~2mQx0H-KxelH4E~*ff{9"
    "$VFpvBluQxlc~e_+!WVd8m0Bi&EwdTn=jnVEo5|(Tgml(6%L@ejVb9vZf8){wA`*_{gm6wHI;Km^UTW~17*v3xxceVZkRibwl~O~"
    "L9IUJ&ZMLlxwA+Xl*<Z+ZL@OuMGSuw<t}0UOYhvJuHRnH4Kii9E1}pvHg^@xIg`tfzsL04ZR{>gxqE?y(YgCv&^UKLKeSw)iYB+*"
    "L#%vil6#oWl;^UfIB;<8MIh#B?j>jw_vPNB4xzdC83N@#W_?&LL#DWixi4wp#$1-^51Z}eBzl)W>*Ejacd|~nsEd=;FR`7R%xXVa"
    ">vZGf)XA*2?`Wq9bau1Toz`@B+SyGcJDI|s5aSGj%)OnHM{bqH8N%98XE<cJ9h}VCo;~i2VO7g&XDocePC4V?cH*`(0ove+&P4c@"
    "HE{Af3fhfyCPQ2KUnfVg?wgz(T5rM0(6`=Nr<0?CzcY^tRyy;k|12lRwoCh*+`w}p%gMgRu*_Kk^{#f#GSb&{vSZeNbe40K(^(z("
    "-QQV@UJrCOCUJz5v#ukxoo%RM17|<-`QRMDFCX~jWJUd^!%n6?J}I1xldo8u!<f-kJBLGB_M3AOyG7?8Tu7?toK3yS$x^TN`<$$8"
    "I=J3B56YR<oC~?LyQPx@=#x#(74-K9Co`^-B+gaTZNHOSrrMl#uI2iza~=2FUv=`^5Pm*#vW(QHj&ldg4!oQ!?pm?d$tv(m0ZvZU"
    "zv-M@JPvN<yw6j>`GCd!&R3AVn4ibJ_s{O;F@S1xDlebb-OMWiY@PBZk^0{}W(s{S=5f!_xyN~HxJ;hM+SKl*yu<YMa^6vTcq#8B"
    "D1CF@B@Wxkd9N6P<T067I3SO^iAToeedk8!d<B=H_vS0PGL)6i>)=@R{A@}(m0!fTpj&<=zQ$AeRj6TlepRy0%>M(jYV-2vxY~5{"
    "Ih)(wD1Wc;E&mjxc{TGNv68(;{$tRqxdq%B*r>o$Xi;Eiix9pQFj~tPT#)aIx&>9adG10%EB4Y|3;I&il?5!ZRW&HML`{|#aBXI6"
    "{{rrQkLgkHiL;$T4%DikLO)0gsuaf3@O_0PkV%z=^{C3S!UnX`QpoMzbB7gn<l6L&LKZ#__*mE%vb4p8{UHy#RX7lYy@kVpE#nGD"
    "FjL>ZkZakqUKCD*{6+6VCSaF8FJx9_Lw+Ii|Mxo<Ze;SW@Dvvf3U9fD9)-_YoLoe%?x-TpE~@wyu{g0`n<59tks?lXLeCZ@^1(%1"
    "rpdTnRDnTvQ90+dMYUMBP}GC5P*EQ)TIh;Ka2MHyq7B?rUc~tP&yhtBA)TIH#Jvzzi;EcMewxRVdi0qJ9IEb|tDvF!Lo0YvtBn<S"
    "ecd})A)d=cWfiJ2rg&GOJy$*|bl@^Zg+2(kUZ}7T((jWhaC~z2tib$7-M9*zdrE8-m=1Viu5booyrcq`{Q}=r_&`rTR`^UG&K5^7"
    "Mk-DLZe|v9JIs}7#VmrlEf!a!w~dSI!6=3n^UG$wHZEpGj^E<qq13cjG1vYBCB>7V*_&9*FaPiqix)7R=`7}GvZQJ88YqXWin*A*"
    "!LxX;EB`Ov&#xkAQ+$|aWfq^O(b2_Mfb{(0zvzHh@dKLCzW6m%=XMt}8Sy%%n5X3Uo5jDV!r&6dMHkg2{*>9UB+zy8l1vE2>XLk>"
    "n@Y-Q+<}tbOfHo$@l>Nr$uw&Gu!Nhpt%piDRZNdBVXEBsYYF?xg4-pVm@phzvfIV3l`uDT=ynM!5AL-nIV;4MT%sFaOKvbNRdS29"
    "G-pcgkg%hKn-^^*_jz1P{-I_WB@bMC4_&AINSoEAI!1w|(Ofbr<({*)M@pMQ(eg?uzga+A%9@eMrLBZ-rLBb%rEU1%wj@NBw&M@&"
    "g&CzCgchY8h4|7=Y@OM9aLc*8v={f!o-Xaf>ci3jtRE~L1bJ4q(!tcMR_Rcd4{j_S53yRM(g~0r8B;nDwvTS5Q@B>%v2?cZq;wAd"
    "%v{J0N0rXwz4>el*cP%aVq46{z0n=CrAv8l8TB)ku7bRmSLqt&=1O^nByK4^2=}qxr92d+=h)7(U0~x@FR!7cmw1o;(1C!`+fYoX"
    "S<0Hf#yd;7OnlN>=1x7omwE9}l=;$cr^>kRa`4Eq2&jKwRF*Epmu0YJ0_B6svUo3>Er%_ajmsw=hL_bt<iE$t>O+<JzKjJIvu2jD"
    "U-q+?@ryyO_bh9{$F*c@#nxJ|m$ij%^yRXSh?rVj#vK`v?aPKxnXZiGr^(K;89ax|X1O-Axe;z;8EYyUPAy|SSQ%@<%2*3l##*ql"
    "zo5JLTiG>EPPdfZq<>4wnA$93YP0Mk+ZU?Pr6MP;KSouwaCbrfiXJqqQN<7%bgW{85MMEpEs8CMEuZm1MQ&6X)uy6rbywsxJ$Qaa"
    "POR=%Yz84jQjs--E!7oUv!bYC7w*rl_y;Q~D;}YC^(tPXT8}DnIr?Y!iccY%>MU1tpVY{5K4a*wa(7m_lryqh)VjQa5MN%6(}nUD"
    "uJ8IX=~1D481>C5pFnp)%l}}}%bIc~-H}&5$91l9mKg`XC|}2K&xkAE4xjro%KxEzYsx>+Sd@R_sa*bxf2R^l)@J>v)DW7jhbu7+"
    "wxN5aK2WbYTxklw@?&VF?L56JF>D@H>8;BFSNclzUsh(7N9{S4`JEt`QdtKv?sa87@V0GbE)f2YqpJ*vYU`qJ&Y>F&P%N-pvAa8H"
    "0Ywo(>1GBPT0*)8knWHUff<Grq(nOGdhglw?ACAH@5g~V!!Qi@o_o&TYp=ETES{z!A#XI5h|6D^pl8ol*PKeFJ8o&B;=#VJsRoR1"
    "p5|PXOe8huf#+YViR#B68O`;mn`&-iWLla)=^h(vZlUy=yXICfgj6)QgC{wlxq~X0T+`f1*he*YF<*9*C!aO<lCd$(eTaNEY65&r"
    "?bJL7N{PLu776~YsY4#KG(k)A@7L5LLp7RU7=GKUc>={`O=GIyw^<YDlJzOg({y@gzvdZA<$E+C#@igOX+c$99no|k>0z1y2xe|+"
    "29Zt6HF;EY@)pfpDmUz=2`88>3Yu*sBu^6x+<lgspbGNkG)G8ktR^Oui@)Y8RNpsgzQHH2)_g}5GVg05yL7s%3G{1OuI5iF?whU!"
    "!qU6hS_IL(mMBwm(SqLb++!_eEQ14D>g2hE7O0b^yR?>5ng7PLRx*MQEr8-bh!#vwy!cw1NbM}GU5tW6>kuerU$sz<DB^2@M!4^g"
    ");VmNTCU70ti@)uHd<Iu^b52+kkG%;;({E^)w)1V$!ejneK1=qlFTvFipI*T6@v<k7Tj@+ZM5Q<wOT6=>$6rN^W`!YX)RO@zfIHP"
    "Q$jMd1k7*MljdhyLgu$xm@i$p;k0_NaB6|Lt#(;!3`@4wbF2s2k|fGk8|ma4FKty+PXE=OK_xHqwCAHra#DK*QPt93$?DeDU}<Qt"
    "qSO2Hv{&N@>GVl=Z8Pkd+K}xGuGO|B;eOg&DmJ30?TLuyj5fqqi`Q$1kl}G{6t-nlw9_!NwJ%fA_hQ<>0X*EbuTzy|KkdJ9<7gxB"
    "$mD3h27f^N4fEv_Ig_jX9YDJd3-tV1I+ID>n9f|>3Qaomz!IOV13*RHTW2|yx;0a04NF63EmahIrLzu4P>UCC(ZQ0YgL>TiYMt$n"
    "xHjlOvv0UXXAhnJZLZD%n3p}#Imk#SbP#Ng`{*2_6IqQqC#d+7VjVCDUrpDsCm)n`P_f(*t`h^n+eMueDpfjFryLsTTpcXL=J`6^"
    "RJ8J*PA^q4IH)sBRTnSP86hdbIuEGK_avQ%RDRxNou^d%_9>lDRDRhd9R%y@r*vhga_&Q2SvqZ`SXZ7Z#762uFW>k;cOqSwqp7P*"
    "=Xf8|ok~@7TXkVDCO20XirUtxx--etIl8l0=DKPa>MRZ2Ma2EM?kY0lkS;EUE>3{%S~A;S*OkiEztm;pp&N!T+2x=c$((y#6!ONy"
    "b*sofzjUuqWw#%?{kU?vSlZS}>psBFsQU<kknS@~P2FE)^?!PkF~e@@O($tVdTKx?^%jz%?|R3X;6U#b6*G|6Gbb~=^{_AMIpXr^"
    "d9cj&fCGPgr5A*!E|AIB^kQ(3fRTkC6=MGB0Uo$sq<0yUKo4X&qXa$ZQi>PqfrI&%tllV9kRH%`Oyw7a={>`$tM?MKQ|}E{MSW2s"
    "QKOGqls<^i`UtUl7wCfutq&@+zBCiX=wp%BUxBfbNX*d3b=TKsG9-N+Bt-gVh<v8&yWv072RTyas(t{K?OdoIPaI10fm%*|reBE9"
    "uU|rR_UPA;uo3+_7&qM4hp<EOiasb7OZ1M(AX+@OfUGt-wiE#8v1NeQk70{E2A+Hc``9U9smH>QNgjKE=N@685_b$+m4P@!APokx"
    "<W9K3bkZVbFoVq4V=$AIXaMT9ff~8oV6c!}{$v0i<I`G$Gk7i-NvS~speO^-K6)P+RFQ|54Z3hO46fsLHt55xYtWA~X)uH<Vld1+"
    "93cr~2KR8P44&dr8N4J#iwr*CQW?tNHw-5c?SqEuz;z901AjFHhkna+!-Zt}Aw$q}oSO}?QyOBYG}Oe<#~T|uF<&^$mk2~UUk#yx"
    "+@fNLCB=A=Ap#8}<OD{GFfiYY_Tu|7Dnj=gA%<_cYXox0wjQHoJd4_9xU5kIkV~UXfR;vuIBiDQ(T$ogKyj<uV)O(j%;+o2{5Xrr"
    "DURcPkI!al9AAur*l`V9kmKu_vdM81vSIFV7uNUVC`;9f9{0ovI*t&F_wR8m|3CH|55dVg4!<D3g5!v=?mRqR$Gia_|NHSqQq+CC"
    "4QJ-~2y-+_r9g*z$o%9rl{flx9AwFQr{iC#*y1-Q@F8NhpP0ZhKQRUW`w47|W4lkxU=9)foH&B#wecOR_dU)D+yl+dCu}f9Pv90i"
    "afvvnpTOk`zIXyW(EB$})WYNK?-Pyqoi2RZ6VTo-={a$ely5un0MC5{_;=zn04qQ|9fQX5tVCnb_KnprX0yzVm$15xH(?-JS;;a!"
    "4DTYgu^s?#<6}sejLiVv7_&jFx@a6o%v6j4u-rUg97>kVG>#>k3XS71%Z;%adV3njGjrWI3IBp|CTR{d&SH)#NYV}CtB7xnJMcF;"
    "$(AnTE~0qDxEp`H2jdzBcqQSL#(iX)jPW1<opr{DD2+!jMlr@PZeZMjUBo2g2PE;O@mnfpRACJHT%h4eIVQ<Hi4=?V{p5TqN?J}H"
    "rs5BlpY%f6k$2J?X|vf$Um~^fWD1q&GCrA0{=7Ol2*~^-fH$!PCsE~CsCV)!$j&E!Q@IyKr=-a8ou}kcg)ls&03ATnDGe&>X>e)_"
    "6Fi-Qrd0OKDL6?4>^x--iqW!DH7Ky0x{LQa^&iRpVgi|Mqlr5Cr_N+CSvJ>XJ;?hHO}4QXngE<o+h?+$$}e7G0txDXmx(c1++c#8"
    "HE62IMWpX0=^(G0WRc1(COPCvxJe1Bc_#4Q=-h4snfr%%CO?V9vD1M1G@qQ7r3y(aPS1jI&}nt7i$6}UBVl@{H<2ZBr?-M^d0L0k"
    "K<U$lbVgXx>Epyn{4{EQ>))O>g+JE*)6mdpww}&sGQQJTn(IyvQ@O7fPX9wCQvy$aARG6XBC$WV+Z0N$#lKCV0ef0$ilFeuCR1?m"
    "hLug{;I1~^N)?+no9?CZ**8tu&^`-HxpdOg2vbk0bWq$h4vUv*GU1n+!apzksp%CWd}-QAXJwn3-lxhOmMMZq4Xi%E8aJImlvq)4"
    "2E0+7*fYzaDLR8vJ^TKdZcOAeU>Qz-d<N6m)$z<tXkPu!++v=7Nu~X|&)`jbpPu=OK-)|iX|tIM@DDRpDz<x{nHtu6Gkn~&s%9{R"
    "h@5D)2>7ho1}qL{x>RI|zL|jZ>@aI1XC9k%6V)QKUZQ*0Yy?q>*-g|n&F+HAC2#f`+2jUuobi=w%@qm9)_f{sJz%a%zBriAq!4MF"
    "17c9zVy=d(XFeM?Vdn7OO7t*aMkS^<n=_Zh9B8-HO7mTiNyMA)X0+Mndm$z^*TN??hbY-e$K04MVlOnepdxH_b5}TQ6q|eFQ<}po"
    "VAVA9H0H2|!FA1n)y3R0M?$*B(tHT(m^rj>jeE?$GO?UF`2TZuoE0I%3TF{HZn8Qn2JfJ=Dr92O*(t2Vvmhj#1tH<=Y^YTao&|ob"
    "YJT=0*2uG56le|4R+HwUvp1=fkN#Om58@A<1wqdJ&e<oVbNuXUs?@4+?k_rVIO5zPI3;d7r%5LpojrGqif#2i2cAjRo^z+kgh%I0"
    "sR?WJ95$45W*G3xYy5tWOQr0VpX<g#YylI2(5V(OMD3Xc)I%1aLs)14OSD);iT!7b)tIyvo2e*og2e%H__@Vd^6;kx3|M5AT5w2`"
    "i-iwf4%fCb78iisTA=Dobu0>S4lM*!{Ocx*R+hO1RtSrSn9UZ?VL#VxDT-L!68a@e1zb-{#4wg~@L(YZ5;RK`!yal`ZpM)TZ0b&1"
    "9><inL>wmn%@P32FH2NbZd|pD!ct)g>lA~nmT=WPJZ@PFYrkmA4rGs~Ec;+-^2`zdvVo%|guZveET2(H=M|R!vCOU1F&42jtd`+B"
    "HZ7|S7@Kj7b=_(g#sL7;R-kP5ez3AZg>HhC9l3Dd$`P&%=2o6~oj;`$MXXSJ|78_}hY8HBYL!iF7g^<^qGN@W)e2$vk{?!3e@ggR"
    "wUS$Ztghn89=v!I<0;mAt7lZ|!!4`#sPI@ro#-O8R=}CHR>A48R>KBny@WhkX01UC)vb48vREG?t{be6lAZrpYZBG1*4iXzr!`XT"
    "PdBX*XxHqp27P$hO>1Z3bkZ6SPo=3f8$=szYXH|ZudM^f;``QttjE?tut;dK2Jhy~kTnF>1>)AxEOl!DpmGPSFQIT_-A7p3*5f2?"
    "vh_V?;kABD=CxZtAscR6zeNqy`W^V*l{WBp$s4hOSml?V4LFxe3~i<&pIl@Eq^J6!&1w?gYy-bg^<<m9jCG*RVRA3c24!MhH5<@n"
    "YyjNNr8c2RRBbY#r=D+9K~A%6s^REn18j$!wP_??DmG0pfU~&{z}*HVHu(sfN3aXpY4bN(S7Y;;Wd5=FLiXIZf%<de1Y1Db&vx3v"
    "z93_PEf6NRKHCjc!uhuCK9Y0O_Av2Iw$%aRWNd3lG{$XxQSPz@MM7I(n?NUTjJ3UpYDJyxB|2e6ur0WShfmp7VF|PCqSC7jZF_M|"
    "Y)7d`<x^YC+k~ICC`0@$ZwoB*$uQtaR&b1+G+5Ji%4FEpP6hlFJ2hlpcItFi+*~{88dRs+Z3XINhpjtfwH;V{DSPZJsl@tvI~SOf"
    "KCttF4Brk0c}41WL8Qgh?gDucVF!MY$uYZBqC3Sdmq?wkE2LtP@9cnn4Y%1<lSk5aHPEQo0TN8#YzO`?JH~Dl(T}PfWbP+9b}z}G"
    "yxm(y)oBM=>{d7Xzo@8vhCOuY$(!tFlAdULV6~s6>`kad<tlqjo{!b`mMjf>dw3bC+xwFq7yCqV^{PFzzGYqZa8LYbUqr;r?2GXl"
    "P?hXU$>L0VNHd?0*_Y#C1x6(Xw0riL`1a85*#ob!7m_(u_N`P>)78G6T#2&3N}MO!!>%sB(S8&h-b{ONE9}8Y9U8Jn;BaD%J=hiY"
    "U{~0qN@b6r+5RC00%!YYxEl5-{x0}o{|PkRRC@>}?ZFzf|4Bsq99SSQ)H#SCk#_)v;P7dOIVgrW>>|F?91bI_bI>HhYzG4}X{Cb$"
    "=_C%0OmOc2{5JH8gC`Z68t(w>j|=Y{GQe7M$R+M49kB17+T~D$EW6eL|Cd7-l{?kz&<#C@hr>9Pyy5JCJ%2`)!y~G6{DH$`=vO%o"
    "&nfYl=_pAjEsuAE8m+>@QHhE=ophW`v}Zd`C1TNzSlu0`vCJJoH**Bt%yAx7h%|OwNM*zV92XO@#g5DHB&cWK<~uTh%uL54R5ZWP"
    "QH#piTz53XTT(|0GUp#hWYQn6I{K2i`y3;%NH_vFbWBGS=a|EM!32==bo@fan?E{DC-?fDu+TZp!Ptd!=%mlO<79||i|yoz5lqD^"
    "l$<dA|GDp!N|N%O@~EnPhtnk@dfKU&OuOP#0{20u3Np3K3F&!PlT$5Kd+6mP0N=`~mGrkeT_FdIoUW2icc%`rae`A9<cBs+-K6z_"
    "6Ljs%wVe8q>R)lX30I)+PLCkN=Q};c#C3WOE}GLzi1(ddGsav_C`s1Mb`}9S#90bIa-M-$!Fe4KUEsW)oGN$TK$a*tZzM|3oZ&PX"
    "<BTHp66Y-_ML2I|bvth(aU#y!iNR^-9V~NaaP^$Aemn0bWYBpJ;Uzln#UsFQ&igSAV4&##WtH<G;;ZI-7!Qw-Yb%_O;sCjhGt4Uj"
    "bDWXqf0A-$6d2APfE=8?n393BH>p&0#=^DWo^ufSdBQo4Nl={QDOs)TT!i1n&Ebrj!?_fr3<GzDGwuv$%phmn8P2#foN;G3<IZpf"
    "lIdJWSmVwDlD5_P9_x<t1B5uvm{vYH&fsXAdEyK#)A<v|XADq#oWC-k<Qon!_gy5(5?2>lXcnHiAo!d7)nx`_j_Wc9xzS{o`FOzs"
    "4D6&Xa0Ur;K{n@tY|dpVm2Am$Sx)I5Q<sg<xVr2h32R-Dt^Qc+a)d<Bb~!~RwYt~>g|~FE$DB8I@dQ!OB^JMmB<deq7aoq{F_68x"
    "Bw~Paw{)&cBZ=>EfqJJa!lj)U>bcw@*SlQqVluki$L;6x6qX?_KkzAyT*ZMbSGr13mA|LBN|R&DUFBd1AmR!nk~QwCL{%D%T$PFH"
    "u&X*)TduRo^fK2uR5~WmbuqjGTtSH$+USZZxmCC;;<OvGu6wD-k2kIdVgDZNdWfarip%MWE9r_W=?Z8%caf_ORo*n>3Pxk(8CS>^"
    "#O}KS*qtBZYDbQIbG3)NLXaykS?}MjK2-LNsw?t-D<xMH2SYPlQyFU>S5%KyPH;sv;y+W@Y}Ef<^FSMLEhH;0xt72{!L<y6GHcgz"
    "><FW-<K(-iE0!)-EM2Zxx?CR-y{)c);{XDiJ8iD0fst#jkRm^;bNxtOTw*KY9I;h^;IWzPlC6rf#hy>Do3R%$M__QKzGE}M`(!o*"
    "S^u)wN2o+*3>)5>3kVxwU2X&$Ip@+RY-A1%d)d~M)uzODp(4BYv4Qs3aM*q%eJ=X~Y~d~0(LgnA*-#{3Xl5r;75i3pE)^fDX6J!S"
    "dYN6y>SmXLYHQ7|AmWN_%vg366<Mms=F|PQli32Q(07h4#Ip?;O;jQzf!$2EzRYJs((63L2A(>Q#qOkX7i-wiA4zAh;Y|AH4jbTv"
    "JiDJxGu*-+B9>p+BXrhBHTEc3bb}3s$H5tFC=;GWv2RkzyBX{|#BBrnJ`#Zt_5(QIxUv653A>OD_|HY04V|Ond-ikkM}qwV5VivQ"
    "H90oG201Y}jt!ZYW(@lSRjhVmf25+P<k>KXFmqtTd1wB8_75t0d<GkJjtd{yzv*<7K@OplCXT>RXM&xOBSM#Jc5y`E7M8#fgGpfk"
    "2eOCBMjUxMadQhtflkhx&rzh3?}|Anl)oC_z{uomC1)a4JGq9VOqG*WIjWc-zc|yV;!ZXPf~d*WoS9VOT?Yp_U&npUY`SvUIS#P%"
    "mIlsz626VI0208*oF!Dz{4Qr1^TY-!Evm)YNY?T>xYT+ZIgkf5e&)bJal>>Dd?m~RI54Txn#ch?v|5gXgjO+>gH+_J6~~G6f8-z^"
    "d3czEKrc_51GqTLg#*EF-2o1lD$EV#c*5UXp5ukTzmwyQEYX4E1AF3O4hmDRcXRwG?Ns8RME=K@1K4E8cTV8{UlW4}o)e1zm=i}#"
    "EI5D+)U7yq2wCDeNOXSZaN5brV;neM?N;RUlaT$KVJfDY%ejpbngj=il>3F8hg4C?hVuvt;r$$tegjN7p!+U4$9aZKO^oxLO6siO"
    "z$|I2AqS}Yy=u-|Dy138fo0VsBMw|W_?2!Trp?oI6D8K)+{DP<J#JFu`AIi9IP1D8(22Xu+<-%_UgHMfoulG51H`luH+2Xo6y4^M"
    "mw&rqZzVt6=2J<BNVi2)uI?{4rkthh2GWzSwHs(I_oUobQ>kymZfmH@=?*unDhl7+KvcNGcSFGHp6`YNg+!a%QF21rO$+`wZt!Hv"
    "C~<>%tDlLR8F}@un=`Rr<HkjT<K_u6kQ=B6_gQY<RHZM$?L4S1!EQlRTCT|L0@ii6Q05h3@ZXPf1K|Djk6SE0%|y3&EZ1}0;Gng!"
    "(GB*YS^M1pe;!VDgEe)~J~z0~N4UDR1L$<?rc&*@+=k$a)$Vqa*mk=?sJ34V92=NhyDL(OneOh3K#h}j*Pv7H|8d_!MJ3DJv952`"
    "aX(A~G~JO2rtEb;L1>J-4Or7^?ohpUO>&3eX1l3-2-ry5-5F5MeE<okJJ6l2@7*Dk5eB=zCi*GvAPUy2c;JtHJLLgq5Q*I$;&jR@"
    "t_K8HA9i}+3he#tF^!6j%=ef{Wp8itfc{O*(?gxgEnny{k19$jdtfQ+Xz(}y-d>Fdz;)fv9w>hNO7s9exNND11qpoV;Y^fPdq5K4"
    "yvGComvp6vFBR+R^6;k<MJ+u-sTlXFM;KLZ?DBxb3X3)hsaIt^qNq$ux<@qd#TXBqOsUfziBws|#{>IPh>J%uCizW|6sojhl1Cby"
    "qvz(4Nfl4^dt_7PYg0UOs7!vR2SPoOV2^S-DRZg^WZBC;dR!xhhdf3AJ8kf|h3(J-k!jl^k9%aQv<H^)&pZ#98*;aLpfn_q<bug{"
    "^d@%_dH<RVi|=z>@MAZ==Bkp63NAFC$1ZYLfot`Q3rkD!>D;xH`e||35&wSfPUgiZH!8|;p+phO;i6B>8+9%OKhtJ#^{CXdKrWnv"
    "kEL;u-c42DBKq@q$_2CH^((FoUHC1Y>qMnQ*KnOl>MgDtRgBN%qLiBdh<lz&&UnWSpvn<<xPheEj0>J`Ul2D8ZfM+aDpI<G3l#8C"
    "FE@p>*>ba~qU|Xz_5rb9T=<TL%Wz>Sc}~DBqLZCQxX}9-wQ^yYu4cro1XXdETSvuP|8N_qnENMg6BV63my3cy+(GVDl5NQa{b4wY"
    "i#;H|g4;!>_$}sMr_vGkxg&@mxZ_mXPL7LSF+2X{B3y13<vt@_@?6NU)MjyCqyFy+bK2}5o}kA)+~lc3Y0e+dX>>yVEl)M%!k+3>"
    "!CK4{s`3^k&*fC)`chArMa9kb)F93Oc&?`tzMu5egAae6Cv<y~{hlUNfvf3hN>0u5#B!Ov(9;^WR-Op^a}7ORsLFI>Pj@O(?Bodx"
    ";Jgyg5ZK3gh69|r<{1M!wk*$BfHrQPX>{u1Z=M-cV(t@9&=A6iXATu-w|HIxPs6i}9@D7t1c7r)xn~90GwxYUYSlbz=`{V%p3QXG"
    "zJENi0Y;U04p2GCaL+*olJf+c^LLWx7?$M^p5s*XyMrevu7W<#Ck*!PiB-`3yC=}H2`4?@5yO?9KY`?XLSOp2(o2T)9QT4gKjW*H"
    "BAry7>NOqQbT7Djyu0VM7F~60yg(EjobR;{Ei8t-z#^Kx*XtymkUrJR6x0$CFFUHZJlYGU+VM(Wz{raqc!g2PJ|(Y6DiM0cD~`%k"
    "7J9`~DcL(-$yDU$BQIEOXFT^xqw-HfyfPp=eC&mpGIQ7qV&nJ&UOiM<^PbmD^5=lpZR|9Yy`B@}e6Lqj!OqxQ6qN_>iBx9EVegr+"
    "4)ca7fN8GxI;t^owKqI~(~`Uo(g_<|yb+vT-sFvIHeb%$lrBw8^*)0rCBhrNJnQ#)`;aBY-r$1xC3_<j6U_F`q@p)Jd*=f+JmQTN"
    "a@%8Xa2gC0yl<1ce|e+#!l6v>hjfm5yf<#jJ7PZK5Xe^ffd91H*$2q;)`LC>Fa`U3VDTM&&Sx^+vT?*`4lK%)e6Zk)T=h9Z-un6g"
    "!`FZ7gXT<sWPGft;>GViHdOYDqmL66$v^Dl1D%skB6(=!Q%su7e9#mp%+{wIoE4wTRHS64PXm=ZtnAZ>Ox_1p?VEi%@h|w`x(DX?"
    ";3RGJ@_9@}j5t2;sbteqAMj!>OZa@G(g}$^P^3r2`Fy1^GMc`BAtIaUOW=e$-&YjA!8*PWyUkGZm7%1r#aERol+O2sC4KZsUnr(M"
    "Qhe7D!wJ5d$cs_mEmZpL65pLDBA5FfB{~;<wUA_|`NAu8x`pp)D!*>f*OW?0^!cJ4!|a*9HdG}+#20G84+g#gz*IK-hEo~aL|+(x"
    "+~WF{fKlOFP2MZ{@~OyZjc+4aCF$ElCA%YhuTZIM72hG83}1L5?q2GPxXkO1?<-=_?~A$n&eHcILXb7SpTW7JzTc>HmXhyJY#i79"
    ";3m1-z;6<&h<=O6y4!xxf9q)YtsuL~`~Z<?W&42wxFyHWkczuh`kkX9Q8WE~$^3nO2u`Mk`2|2b<QEI$I6prGBTHKS5*dw>Um^2O"
    "<wTkK)sU+aenRF|O=QCyzc#99IpWtxWgJxfV6>^Z+7D@Q#%(_UsPFCkkYC-q>j#cfil4s}>yH0Ic(u*<Ux5(uhCkQ~?v?)AsPsU$"
    "KODYtF8PDN)tTgf03E2F`5%FJs=)s!us$t+loCr0`|DD1qp$vO_&Uk*KMhe4-`^BYZvJM#JXiReQ;A_4|FcxIX1hNY@16GkmQ?XZ"
    "xxW=vI=aChj)(*E{T<-7G1cE0g|XfKE>vt>-ye~i(msDrB7Vo;pWNy452RA!o&KR<;hpslV^&OmsO3@>{WIxu`wRYA5Qfe1uS9b1"
    "F9e9|f0atQPxi-Fc6F0K?vmsO{=-!2<zfFZs<Ji7ABniiQU5ojyVU<bU{dE<(2%Y=57zj6iStrGHj>UOQmNvO^N=r!tT~Tb;LpF$"
    "?|{Ja^m+WdE68~pOoNx_U5JL}`Ah$Q$wNA+{KxqxaFU2TkCIt}`T1{*wNAivW}OK@!QjB$fZ23%)64*9%V+)ySW2aStq%b4%|#_("
    "Efo)s30P01IR6Ihr)$P;2WU|ZwqgK~x-f+R18f`tkYI})2{;Y!umJ3VQmz4($Wqh-+_26BoTmyyBmjx&BHaKOhix<p$RbOW0sz0-"
    "1zZ9(>Uuye*=-sC34~EZz*V~Rba22Bm0s>2aGT898t@;LeJ399o6Z<73B=|je=2YWl}+OYq99>H0=HrxeIK}=st$h&JVq7o$_Ii9"
    "wEo{fODbmF7Kln)VNf84?hU#V=td8uZw>T7f2{X`UUZ4-mOyVReZ(fvkFFR!6nGw+(~H0`x|*L67)iGrNDhn#TQ^V$JKNB}LF`lQ"
    "fg^OTg-sxw@jf;OKBW_Hoez9P#j92X{-#rcCkDZ&<^8>&sZ=)oZO}qkVg@13JKYn6ICgtnkOonR3R(pmBxp6OJ7^6nF=#EuI+l6R"
    "dL#>nf`DlUp+f`8SKG0~1??fSSwVa8ihUUS@f!#5%7b{#A(CzoWJncm7YDgB=RPO^KM2G?$v!9;Baz5%4!VegB#bh;^kH`p0)v{?"
    "ph~<`6$YZ$FxMcU8$q@BHF$LeHBj+CtAd*FsF}bmvIS3p5<BBZP#2E6@id~@jZHx}aD-Gj2q<3=WP$Prf*w<`zpn?qBRX<H2t2C{"
    "g20ZL7a9cH1*`vpev@3OVCerRUJafKtTY%Lh*72BMUWx}@1qMp#s_QT+6L>fG=fc$`v$v_rj^0|RHgh~a4^>9V1(ciwZVnVA<CJL"
    "?Sf%g^e7`3HmMV;gU6_p4L=wT`<~jtPsr^*!N^r^lm!FrE!GSE26o4%3x84Ry*(EsakE`eMqqMb1|!(HpavPwg-w*~^15)4id*fv"
    "00vCT)eG25+A}Yhq1brAo>B8$IFE$B>jG-Cn^_kw{Qnq2qC=w>V#xWT3yAsE?}Uh<Y7`<1AzX+&G+rTawX60B(WCVD`H&M-tllaF"
    "p18)RL(Y)OJt1&ctymEfOvThYLrRchoe8O=()%Jq>Z#iIvJfGiR2dM`KsV^$4{4#YIz}Pwbd~*#kPeo4NGBS{$b@v!WesW}y+o`x"
    "1eC#$AtK@*GR*1@K}|OVHQf-@bVJ68$n+4X;6fg-K7|0u2zkbe4S9j@pXuZ&x*=a6yS*OrjYLilfy1q1NGOXc79I+fC(5i)MaUMW"
    "hfb!VOKU>W1<zhBbS_IHbRN7)L$^`U?v0_lK|lEt3O@4UEul~r{kj;cL#0*PL!mtFZVW}>8$Bb`7Qe#O_Ct}vO2>wJQ#p(H&@ify"
    "-xHe0oYT-ss3Sw6VO%{ov<9W#qR@JB$s!c@m(TrBa8uvk2^}M|vO?jo-0Ts0i%feQdJlExP}CFF-Uvk{?QwPJBP!`LCG-WA{%sig"
    "8%e~?uz6&Ld>HD~g7UECBxgMAFr&;2JBQ9{31P^wOTL7;ku4fw{>1xg7|g_vZVW>xr5F>IL&=;?VF;-6K7_&VCSiRTp!rv4!UoAU"
    "&#*DrMa75R1L-U)3`h|53}1zdHXIJ7yi9rcW=2OIz6+B!96Mq6_i!{=yTl4V0S(9RaFA)jJ>aXaAMTA(QFs_0<`Vna;Y^pD@B-GI"
    "@Dh@k5nhIWG`xk<t1rXbs61~<csrKAaPX;Y+rlB0*0T+NPUXMqgug^Xgel=asoczt2r>L05les~M{HugKm`$Tl-Q<60CJex6M-s)"
    "Ojd+FPC*2c#KYSnAl`Z^7Ewc{q({^-S1AIr^p?31kc!WF6wwL{E24vZyb{p~c2UH2DyjP{qL0#j(<9K-Lc%BlZ1pWuBT&IDia>um"
    "S&s-9@qRuNaUTssOd}ppi3O4oSOPxXi9oGx?bis1D;tU;P~crYC*mCyy?7<!Jp_U+5g#e-sf_qcCx}jp_`=Z2Bfe3ob*2#@=-qt~"
    "@e8ST1RSkD&5vY}cBx1SSoNq!N>M34l}IHj{e3V}jjH%bM$Vx!JLDqgGZ=2<BHYW7>!|d<Vv(DXZb$AxleSBdu%eb#iabWecZx;A"
    "C}2}?q%nek8<A*lXP+GDLKQVyBjGLoY+oeIDoAN0SWd2Lk>{bkIuRMo+|7}xR4So2vXboE7YU7r8Y{9Mv5<IV3zh2Yh{T0Sw1~Wh"
    "{$&Y~SPSI?B5zO;k%f`3sML#|NH|3<i3IE$B}OI4*(eo;UloO(r-e_WHZjckDBK^HzD3y)*_tSOR$`O`%RI^v!wJ8_OwK3|5R0PF"
    "H*f3DC|KIYkf;nQ=QTeni^?ro7&Sm8{O&|C-5+j5p^!ZKE9w;}$%~@i0FHeWh0ZQ&f@oRNs}_w^Z0LA2`hi?Gj$R6}c{I{5WnMI@"
    "6jSC$Yf!O;U!%7o*S3n@Nl0xp`hk6Hi#|Zw*GD6J-SH#(6jm#<Xdbe<#OQ1)munIY*>B<eXq=7SU(s;g9?y>!61A}CR?u;xyXjQr"
    "&Cw%NUG-cv7N6*G43vzcZ!;vE=tuBp*NJ{gX3dFyk0(D6nOD)k$fJRgM}xAn#wkXW(s$ou6c8K4C{uZpKQS}uL=*Rz&9GpSi7}xv"
    "Av!UjBwvh+0U1KBGX`yRzRrw+NqqU-7`SDuxEF&fc;a3R)WS=j#RRZ4V!%^evo{8tU`#NTKb{|Rfht_R9fR0&uU<?Jm3BEC1AczP"
    "w-^xQhtI}9x}(1_rWJNJqA?vXNq34t{PlfH%pLUYn-_yLrBf*e9TZ9;V$i3hIwIyJo!1}|^Norvl8J>I!&<Re6>xWAVM?j(5sT7v"
    ">|#Q?V}aYpq8uIzYYVCHSnTUnJ+VN2gN$N9d>!tKwFciP)`5zcO2#sLyI5D|3(%3)tFhRuW09vjuw#Ev2`{xcNuuZy2Y=8wRQKZ)"
    "sHoW4I8bsrrQ*O^{u~uInVh*Ar%X4;3FD@ciKTJViN06dOuDr~Ax@1>Y`2VqqtQ^@T!NTu0Xa4&ZV^Lhh(jbIKRXV68oZ0+mQ%%p"
    "{J0f#*~$fRE77^bFm5#>`I<PSSyNZUZJ}yX|HeU$bgL+CF97bieYogxSm(Uk;|@|)#lAS?E43YQ;NX`k$DKt4_9@Puikhd#InX`#"
    "MdDE14(p8rJyv#JoI99oab6@fB@U>jt8^Sv`HItV06PSG;vhyW?Tm|}VyTDYqKWZH9DI!3AI7EA?S<RoK*-v(Ag%&IQD<B|==77~"
    "Ks}3Vrm{BGab4&pRS-9V#VZa-kJG-m$H>9so`Be65cir+7(N*X0$&_%%DAsA4W2l$80JYaoEx4rRZ6$uDbN{Yl&6R_b}4TX-F+Z|"
    "2aQXRE^ivRc05E1{3ASdD#81kw}3AAc%Qe5ZjMmpZJ<j2O+4H~{0`nO{AJ!ADkc`gLyf9GnRkdP{#D02LMLS%<!MpHCoMcZsvq*6"
    "cMN~t0K<?<NbTeq!3MXCcbqQYufscuU0;G{LdE9~^N{>U?&qDOk~<oB7I-ykempjv)MCU7fpklR7e=Qa7Uf~3x;V;<r}BR*@{;H@"
    "*B!iUIypqZ%cZ-0!+3d6jXdS$<2MWFuBv2SA(_(3yM%|O2pf2)a`8~v;-Rv|L+r<^A+T%W(@CB$dG&aRf&s6QYQ;PAaE^KKv0KUG"
    "wXtG(?Rdm&5j@=Byjyh6mrNdtzPyKo`tTmH%z212c>m!0V|;&t@e1>V_koaSJlyX*-0!^4bk-Ap-WL?AGUDNp8;@-HQgpmDQ<#Vc"
    "EzIY4JgjfyC)0Udaq%i-j%_^LZsUQ@r_{tlDS9V<Hl0sx;~{K&_;>tLI`30#{3_;Y5ZEi9#P6c2M;65IVV>AaS`Nn_!AFfhN~a#Q"
    "i$@alIx^mz&aURg!)P%7Q#>pNU$n>D;LeI?yw@G#qX^j;AB{g3%QBCT!*|rn;vwRQ$4QI_k1l=)1JP~*e0>uLxT6VTWZIvE8BDm7"
    "0CPr(ggHc1F5v{7)@hyqszd@<pr@1)P7xVlf*&3t98ZAgGXYJi?p;d2EuH`u)Av6Upp;Obo6t-}_e@K;%IZ$Qmdg)HKpdCwH+gE4"
    "0MK&j(gc(b6JWHHD8s~{i7H?XCaMvIj>H2*EHe=^D$x)FwkC;KVLp?@Q#b-SfaoV$5Y>MYEn&Q$XhRjfwj??OP)vjd>#xK_i2aSP"
    "Bx312H6t;A(vMk*Aw+ytB81LO3lh_j@F!*i>q{&`WSfXI;nv(llnQk&B;Ek3o_G_k^NIIJ{^vx-rZ@2kK%>OBVCyA*1vv~T?wZPr"
    "xX<h_t^n=p;%2<XMR>qzbY29<FLm<8(^%>+qT%P<y%&8**3FBkX1nt)Mv?HMi^-@WUrYxpzx!e?a)yi53}A2(F0ZM=i^HU}^x`v?"
    "Mv^>!KS`DOGKY%)#YvirYo4^0dAt#f_#|yAU#gL$N6x=VLfHMNAjuSYMv^UJv?O4zp(aVF3*U833c{H$N{T?7)szIPYvsPAI4Y7u"
    "ld^#UB^8jH>Pf{^!Ad-dfs2x$V!G>-)QdmPfXSPap5o{kt2qg{iRQT^tSd<{L4qtK^Kmk~P}i+UhJSN1wuHI!lV@QbCac3>(<K>v"
    "xhKn$_XB=RJ_w8V-N}|jcXhHA0_9}XqjNVW;~hLClC#N3S8_S1;K``yCD%}ey#JEx0dp89BOOadAKRTjlKb&7hLeZMblv1zL|i)g"
    "4t|2WF&VA$_V*?~CSvSl+=IzDUCD2WLR&IqHp%b7@J=B_Woe2COCv>+tXZ4_&UK13o!7rAMTUwOeos-xV}J-1Yf_N+f3{Bn7d>Si"
    "j<Qlvf=_|1f?Qb&5J@xp6infi6buNSQcylmL5VS?5d*x_l<O?>6ckibUP0oU@|sF=gemB<`5`Uk7rC%G74ki6^;9$)2rWsSLA+d2"
    "XXCV`;@liNmb!qr?oZuF<!Mza7+tAw@ks?UAoVcjQK|uzWm%;<;~{vush(7>Q8pFi?}F0QC`3-FF$iT+6A%)nCX=+NR3ViVb4qQ&"
    "^h|}~$mm!qNKqS#Q-2e;vNU+?iEE{;!-Y;;Pi1oUq4}{?>bA6lL}G3l3essPNT)%cvuj;iD3w?ho|a6;)zi`umZ#+~U-Fo!Jgt+A"
    "R;R&Jirbln`j_Rov@h7Y($X0toOC%%zI1Tl(swbB_LBoT>4!;|a{3XnttI^^**KIA5Y^T*9Tjfn&~zgZMikRweA||8Ms~kXHz!G6"
    "=~l$qINch5Ntlk){_%G@ZkR2>>1ZL^E0yj5bE&~}pil2Y(p>-wtEIEi*sv`f<<VDj(%s0T{plcBd$gu|LoAqnp0L%^k?`C;l8##~"
    "YF|1w61|4>C^9rR9c+mDfpoMx^L9x`ROI+O9YyigE7M!RR#ZvvKru1>Ivf(yk#Ps!Oos^bO?o=c<jw2pfaAh#)Bi<#<h1l>q&g-Y"
    "$XwEcbYO_j?9#uHhv>D6f_!a;7)kmoL!5+oX2>${pP>wXM#gl~;g>O=kO>(Jh^2l8GVj*`8QLVnC&LAcM@BW)mkfw-17kDp!WSol"
    "@x0GK*`dcN;~R=QnSfR$95ZJDH_B8a?|L)Wk)<;-cc2YV<~~xbmx<s+VrS+dDq^=g^C$`9W`Z{LK|d3jy;fAF5tR-5nTcKY%au$^"
    "(vg|zg{H%qKJX*Tya+>@%w#eemzhBfYBSL;>hZKp1ifYtGLb7y?97C=`%y_|4_SRavllH8G65B*R%ap&5cXz{!FE3rcqMN%6Sb$W"
    "=Q96B9{V8^b(2NLna`<Q#HY+J@a9v`VuA6L1?ubG?^)RN0+(bVOE6E#g09$PY8F}-Jo%Lc5+&CzYYSq>m@Lro{7tg<QR#c{vi6hG"
    "Wm#z2^5|0*Y9{ZGXPu^#9Oh@4VFAp7aJrV2g+AwBerCl2Ov{3y$d>#ph!C?1(Qs5JtBgU-vzmzmKMS43E_-M7QSqRJtovAlvL2F~"
    "dRZ@s>c3e(NUcV;GO<6JJ%em?&sHNf@3O(;Db7YLk_~^XY+L39xC^t{%z+nCSd<MCqGVcjCG)CQ(z-eu(<FFBHde}<i`oB@JtQ08"
    "(2sA~;Db+}lKloBAp0%DAI=6uB)%y}l`(S9Q76+gb7r#=bLOzV=gh_Tc~oTJY|ea^c@9W1ISZ-6+4DKeU`&^@98ax){4y<PC5|9s"
    "%2^AQU=C2T97rB>P(QsInS*L@@R^*W<l0|3I%M+g9CY<0Ir>y0epZeFRao*c2W{YNALLk*r1Bg$(DiaqNU!hDDWNjzD|2v}Uxem#"
    "kboOGJ>>lPoNH9+VoA;z`E@S`WRYt*aHt<j%Yn~<lXniP=R5Rs9*_%OId2%x$Q;}TOA~WZSbaGocQ%z+W|F&*SQ+LnBCEY}mlLm|"
    "+#@(|x&Am=xiRp|%1xk(lg4t9qSw~twh`5;+#aGQmWx7^!PH#P?Of*MK0~{O+~=eyCr_5n3b)8pVE#_tbSn1CE^i^7Tqm1{2CwHm"
    "^N?k9C+0zjKYLN$Arf&o?=TfT^CA!3EY8U1fow9VI`0&f-))?C1{W>Qg2}1!tm$O^qC5u@9-PM|VlH{!ER8%+g7f@|n0(%O93-P>"
    "+V;FmDk(laul)aihL0RKPr&NVt7n<#35jw~UIQyJ4{LuOV8gs-e8>44>&%05jmY&p;D&j?4fC)s<YE8J8^JNco4i|?26^{Uvih8d"
    "z%lO$Q9hgZjNA;)dy5x9ZIg!`EAKN=^~giyp7)E{gYsE8Y58cQkPq=tKEy-$lGvv6vDN0!fo39qDf1uYuO|DK=5HfGyYh`m^Su01"
    "B<^fJK<Jmkd`BvF>vR5jvY|RZl)S&2UknXKei>PGGQX1OnB-q(z6`<lDgPm3fK>oV<-^PZ5Jgt^6sR)>3<aABu_@TXGB4PQ0WodC"
    "c6{GSSYrh+mn#5atw0w8FlK=fm8vr>fXiF~g0TV<vbwbZaeM*N`~p|RjRoE$>0v=QNmeR=K)9fpq?{|j$teJ2SAbxma5<p4LNs09"
    "tXa5)SqciVqMe|HupV0!RR{{vqKZOv?*2Ah2-mZ|e+zBlL0-rqqMn7&lge=m;qsiMT<F6%ix>J5{rEyZvhrbJI2jQujHayrHWbE?"
    "-|>YBWK(HjI+*hzg?az~T7dPp5H^vrZiS`9eP&@5&Qu|m`RLHX$7JE2ON5FRsa;YetW}plGQYHdh?ZSKo_lE-6}`^8w3f_wymSy+"
    "s!M3rp)mOpEJA;1UkW9`*_Xmdugs+a!j`yHNfv&%gz4cTxHLqSRJLFG1QM(-RO_9jNQO-Oy9g(J^Vy>5MCNc2_`s2|MJuT2<_$%V"
    "0T!XzJU6WfkfY0sB6xCLuP;IilR2_Q@C^$NFFHrY=M`C!q+3O{RJBOI$e!GgE`pNintBmJ`65u?iV&_8fpu9_K*c?yiopFVsv@eJ"
    "i;w~p0fcPMDypNB_um#ZLzDZd2<oUJL{CLuAgC$&MI~bS#eb1}pJE9(K+h?bqH^s0#fZl*lVVVewAL3Nrm{<a6>F1&(#3{E`fRZa"
    "OQRSNL^1fvGMdE^IEuu8R$qoy980u?#R)`pT5&R3B-$0D7^L;67{Oj~4Vi9G3>>~#Kqtqm7uPcnTZ!_j;to95#k?=HJ;lBFOvU}g"
    ">`n0~6<6UD19d3|8*8kw_zsy_T?{&I@qKbMr1)PP;D0FokCj;bkt|$Nf`%j|VnoTS1U?WYn{m=hFlkGUU?6j7EG#i0;vOZZ@erP1"
    "B@i5xm=p1RC0O-KfMu3&FhVep$CN~4wv`~6dGopCBEpwlB{^hJv7{Lk<PzNJCBwwMz63PklK)8O-4bviOT_?^lu96uD^<awTnYon"
    "(%H;<RSJGU`(P>5Jo)U>jSPXdbSp!TF4bY^+NJskxJscxFLlH%Q3|$%e{5+Ow!2bX(9#r26n>PZle7<|`Jn2Vlp+u<g)XfW_^qNz"
    "Dd6!^)Cm5&UwQ*4tn?0J?^ODf>0MO{gU!-+RL(BF^aD$y3}S{dC6;;FWV~@1Sn&<oWe~5GEl2QHwh9NBePtVvKa}BqFWXNfkC*A-"
    "Ko@UX28vG8$uc7{v!m=Jtjfwx!_=hAl+^t!L-9bUU*<rp_m?@69q-G~lH>aBG8Y)Xx0P|J@}t%=^i8YsEb}6Q#btryRcaY1GChrD"
    "5maX5_p(UR8CnLN>fWPe&@tr=mZ4x~tz8DTOh2bA0UerNmL;MGa9IXyN6PYv&&@JKY#$Gmb)#=r*(fnJErSNjY^V%a?SdI)xQYFm"
    "%Kj#gr<NfedHl5O2^HVAwCpJgg*|025sP8_VQDQYm!+~#@0U-c6ZQ4Vm5J8L^2IQ~C@x=y%T}(9IIbMR?)<@WRQ;oM%k3C%)pD?Y"
    "=2ex)l8xr&8C2|EXgOL<EKDoE%y?3kLlp3IQ8`RcHoPbYvADjf9PUgFisk5~xO+)CnoE7~D+j{HQ!Kwvr<`#se++JB`7;!d%b(MU"
    "%a)dZp%U3Q%fFNFpDSP{dvRrjINBFgK-gTDS%Fp?GCCD2(4^~O1%S;TuPQW9C#cwnWOASaVC##W74WN>Hde6<3sVJZ0cZAC96@?o"
    "fr+);y+V&l9GG4K>&)j{Dj;z9&{qLymdIB?HL}660{`3I*a}C$T@@}UO;yB@RhKG~$&QQ)%sJm<6;MR>rdH(8iOP#A;Pg6acSSiV"
    "E3Bv^F?%YI%*#%y=%iwj=PJ5kDPA!|;-6HYXz|*z;x+!k3N%=KIjK?>QRCCf2_T77;$K;>SP9Tpk6$?x6j_tX+1TkSLBA5ssD!#r"
    "uCsCvgcFtcgd4Y4f-oxatkQ;D*i-4iybQiM2hLRbL+!0s$+%fpq77J@L1hG$sFJUQfn(IGN))W}iz+XYA9j^VWaw5ULc!v{D=Vn@"
    "%^j6ODr#}3@){98ScxsD@;U}?oXUP8zPu8PU?sdLDu+pIdL=6Ivn4B0o%yI(2}_D!_bLIA-ma^B1loS(3p6vVe95@6SN>qo<H}!D"
    "$!)L-n{*X&%qlb)|5K%mE@ARj)375{&4gH@YBrU0jjzJBtC&!=1^-DE1oriNsx;AE{&tlflZ959FtJM&N=t9mt3Z6n*i^-#GkMKb"
    "p-kPSDu&tct3We(v#1I!-c<jp0>h&;x~iLs$M{tBfVrbo)r$<U3S!ag%~f}hFH}8*T%hVR^0R6QIKNfPP^D)o)e{gMRv$+xrTQFc"
    "xl|1mzuNk0Phz~P+K<YaajJnRa}QP5VH2!IRCA=d8jTK?&8$X2&R?v$i@9~GuLF?Yc^QfIWn9=fk1o%qvf=M9L&<!3HR7eq=)KB$"
    "eR&V;2`n!kB(+~I>rwe1vX>1|L%eK{?eQ{)N^aV8Ig)%YyPQnr-q>93BLCT5Mq^TsKbMCA-d-M~6W+eL{EkY>gx4&@DT=RI#?0xO"
    "<>b^r4Nl@~ts0mTq<GXIKJW~wft-7w#uC3+<48osY7lwUcwlge_`MqRIV#hrftd7GO*ZqgQnIzZrh-nFIbU;`c`=`gw?)(lP~-Sh"
    "1N=|7zowOZyja6<#R_Ynt_h_z-IT68QG-*wxufP9mF2Fg=|hI7QiD8kzC;aBtS#a-gH*Josb+{S+|Q~R!}8TsgY+o<ObvPyr^(g8"
    ">vd;Z%^lJ{QgfGzocmdG4>q2wYwi=1qM8SEg8SN<f2g>0N)7tS{d2VDCGoMZLDq0Cqy`TEn;dJ<8G>`C<~@~|qFwU=RLG$kl$|H!"
    ")Iha&;B(Cn${Oga`3;EGwB`@fYPpt0T6EBljNA^b1@v%@)QVA2%ZIh%um{~<D?uWxYGJp#HlS98ioGqX1r7Msg<2pXCf{n8Q_0u!"
    "YY~Ud)34nQtJ&JUaNVc{(bRE8?GbX}d95MR|6jGINTEV4$m&-9wN6wfi`1fP`Ihaq5UG#4)x!N~!oph6cU3)W&lB;DwE^VntJ*+9"
    "3~PhPqVU>aLTA-pAmmtW2<v-oC@Zlx4Bx|9-L(-c^IAZZlNxKIa0G<17CQV|aQkcHiGiRN0=DGewP<g%MymD_rAd2gi%G9tZ3#(>"
    "sjX%-UA3V8)*q{_W32pY`QY5E*Ipz0_tav(zP(pFK(wrDQKGS1Q2UH3{`0vObRbdNT9BM#5^6tDIfZ~)l+ZP2)}k3n1x#G9e%7ra"
    "yt29tWQuX!UNUg3ZXXqwGpjoYIz!zd*7v%@ti-w_tnRv_IM!sD*J)vB<2me@b-Eacj_Uw>{C-nsK+;3%Oo-OcI(OzH*7=e{4Ru(l"
    "rq8R3gYdL2ol3}ktgEE5Y6W$Cs9x(J$>UG0105meUfmGhewgf-R5yb6Mm|wDhW8%FK;^0KEunRF|Dm^G-8;POJ@e6+W^Q#K@#quA"
    "XT0tUe(x*Bce33Z24LihC0`1!;Y+i+`7$hXKAN%dQE=hQ;}~M)8Z|!h3_ikB?J_<J1ahT(RlIT<%a#ve5Pt>{`O2S36b<=m%+VZt"
    "Tt0LheAI*Zka6%)3gRP@Z9c<ah4)*Hu?Ax;o<+#xn#2dt#Rt&EhXjTXvuZx_2|mOxeB9AAnvb5Ch0pm$$XGM@Xcl$+U%n+_ckvPY"
    "5AET@UbwG-&%uXrV<qz8+ran2Kpw~U1ysUE-0;GbkGNslasEZBzWo&+-kyoK_$j2kf}cSpClB(mfU4>8;a#@IfuBP~RTB7lbkf}*"
    "ei7?CzZmaXg7+)KfHH=U9-9Bo;UiS#BW&ikGfN%+F@y8)pCZxcgLSbkivN>Jvp4hqpcHgpAcB?^1p;}%lK%*x^Q*}bOdxV@f=OU&"
    "wh1PaE1v~$k#)Z>P^F@VQUdUgo@5EYKU)5eK#fZ2WC)OXnOh0wk=ynHK$4@H0(h|QjS-*=eW$iy1*rIfwM-R8upahEiv{R^YnmWH"
    "$CkPK1Y7@qjN+!uh~NOzJVXHXx=X6y2wY!#1!z+(u~Pt9iPU9*133^QaHSH}vjuKUP$S@yT>^nGjLQWVuvW|!L{jnmAVEBpkbNvj"
    "WqlW<vCaqpd<q~iX?-L>nLq%TMUY2Q)(I{Ve-l9wQm+_68Du&FVAlyx1@(-2M9=^i?+^j3z_yACy2)Uc0Is2Tt_b@6|HL?*=r1Jz"
    "sIdEm;12FH0kY7?*#Z<DH}C|g_Ac-ipuy%*Q32XX&+`yGqqBNV1ZcCl=8XViEO}eOTSO}Yz;C8$f-lVBZy@6JEF9H~GGD}*hbVl7"
    "ZLgO@A$42*#Qz_ov0(jV3?RStXfRlhl1n{A&Gl+ftJfn1bDvfZZ_Y(`>H!7ULvdS=(;auS9wBl4dJMR8)bA(8C+dL@*W=!<*T+Di"
    "s~#nZdK1_htJlLxsvcyz?3?w7<Ldz<)!Tu|Q||y@uX=aFb*X36O7-4oSj4aQ2fM8vRGa%V>q8kzQ+?F`zeY0vRz32!dU$Nr<ILAz"
    "q2m6Q^~j3qJ28+H)gySRAHoh_|CE78>R$t2sQ(HaOejO7x`f!2ZQlwNnQmD^C9*bCr~>>>I0NMdA=o<Y_Cjo_F)BiYlWY2f8kid;"
    "Lfn}q2Et8@2uXN|{JbGFB#-$*<nuxk3}i_{WJyBc#IJ4$-H@gT0iX;CQCvt}EJRDt<OrcJevaag&>sVZX<;Z8RT>sz{T9a3DW7D8"
    "s51$n%@QI(6(XMzLeRHszYryuj{`!OhzYY;62e@xTD&Pl$xevdPY7X}5I3JtKy*rl!=z=o@FubPM|c<4RtUsh2nmz$5n1<B2u4QP"
    "u<!|r3PNN&Mo~h<W;d*aub9vI23A`_zzjl2F&m&Bw^M7FLN0YSsFI^L4YPsq9B5cTHrO{T#7@$H{HFn2mm<9eT=E70Yz<hK8i0~F"
    "Af&$WzCnvh*vU8GsyE<@H=H0%6%DxH4L~~@5OXxRqN7s->}wj(Zc53a0p2w_F%38a4fvlMl8EP$2K-wMeW2(z+@hkX$qi_p_Fz}T"
    "U0eY9hI_>4ZNnolLmJ*PSz7}(rya5lA5ffX{0sY0ZzGFrABD}fMk6|G9@y3hSg3IpIg#85YUrD!M$FhoEU}G11{<9rgM8cQMIx6r"
    "rct#O*^Owm6nLibCiAHpktFST-guA7dRa6+q#}2X8nGoldC&+1_h3RJV9P&4jbN3PerS9J$Ek|O*N7z=KTri%heiY)pEVoN@Nn1b"
    "CYVgAo^L{Qv4hiuV1B7y({yHeX_`-^8)Ta{QJJ2OrfozktO=`o6B6$xoXMtx<Woo!AUZFrCS4M>ze$g9S2rDJ7L6to+!sx@%$m^z"
    "E%?;HCSVEUN=@k~G&TWdYeF@ssTJc2##P)>P2IR>n^2@|dJDg%)+QimO-OH>@ag{8H>1mFGgt)8*w~t}u{A4_3y#eb$mpl$i3rA<"
    ";WcSn&^({j-MoOPwl`zrYR1OZ41A|~EgH@L*9>V>$&Ka%ROR-8X6W;7Xf*4i#Imya1YU6x)2i77iJV?D8k-#9HbabPXx|J6S*7^q"
    "VDkDv^92U9YUWX?tL@EcWUW{;c6aVrGwc$zy_$>2UWsNX*CbM!JE%B))C``Nqh>SUi)Iv)n^DMWM!~K5En%$yQA)I4&>|1IM2iwt"
    "?eA-uN+<6By9HhAe$8)LMp<mlmX%Bb(y|_Pw-%h?76?dNusXHqk%=o>^jV25$5`eqsG7E5!nPQZ3D;XtuWfOqvLo!47*O<EVzCId"
    "#KU`~B>`u(C4*UlS|BDkn%I(q8?6Nt+T9ylN{~pjU`0Py)Y6UHtmPW>rH^DzZRuxTG)`1wTkcW$sS8_ho3%=#ir5Ox&79HJ<=9tR"
    "SK^GdBBng_rFAEY|6#3%iR{tVqg0+dxm6eHln<>&<Um_1y5*7NRy#(s-pWRmwKWXy-I~SJ=2{z=P^lHkb#hfJWB=cZy3D$Tt*;q1"
    ")D@K1VQZlmb484Vv|Z7{BYn6yUO@~I^YaQkl==g&xDm<6SKL|VSG@33#0ytY3o_Eb@`APE3f@D`>B<`vCa?Tqexps4%5}|eQzVl9"
    "ZRkkbrb;fb+SXA8<?*&1RJ!bYn*o{V+Q#(cd*9|t=32I)t-0FGwkRqqRosTHv8@Eg*lnexP_s=y&g!&53)_Z*Y5Oe3(XAcEwB=9R"
    "v7595K5fV5(GHGeSbRI1;lQ;+7uO@xevwSL+n$UcrGOp=5U)Lhe5LIWI4B=&uO}1S+re6B2L|2V#8`Q^w-H(M_Aw%s-2M{3zO@~V"
    "f@a;mij#5`mMFuwu0nIRY4j?3Lyt&b-HSW!Doi1-x{?KYS8=uH{CySB)m3zwk8-{GH$0>|q_7`%APN*lcg$sc4>~~hOC0Su3QNHb"
    "9hOFi0ofVQVF+*1j^pH>Wd~~i=N@-pXNaioux9py4j)vtI#5}&KhOahMF$)uI>kXE=){iO3HOZ7Lzr!yUYOLK7sxBe&O|Em?nGzm"
    "|G#E1dtYZRu6t)K^98;f{({b4%%9Ht@E?ECiQT{9L+2+<_fFjDlOA?W!ppiKRqtAWG`H&z^9Y*R?YUh}|Nk0IQj5A`h|bC`XoY^Y"
    "c42Sn!Xn(QL^iJIh6uSEtIyPgZkRuIyHHxA(v6tN<iBnN=~cenepGtOo^HrdzI^BoVq%qU7`S$R>c;(TcD*~C*l@a0M*niHJDo}|"
    "XzCU+jfT3r$&QBZ9wv(D1`=g;tVfb4eC(0MjPF4MzNPs+^NHk050>kmlT^BVNslXY1NZpBF?PHsgn4N=k)75PO?KJ!VB6@yR@sw8"
    "CZzOa5QUhY0zA6Pya<hRdQdC41~l&)3WN>O*H+>PMo-rq$wK98C|O;D+wh-jnRxLvOv-E3WTW&ogt6CZFoCY&l3xQu?HW26^<qou"
    "h3>x>(*9n^Gp5${LU*pwYsh$;^nyGXt=H>DhBABos8|H;MS3Ql(F<#xxaGZ<AjRvgCLh1{qH!17t`{WfUO=$DFLBa)(avNo`#Kij"
    ">vC|6x~_<u;ySW~>q~KCTu0OGBJTAhI^!Ri>$oJ>D{y+Qqv@U1-RoeVW*@lz1g$EvuRkSko38&M)B5@_oBO~<>4PoVY|B1LrdrV_"
    "hkvjSUNqA8`xcX}PJQUFblABMJ9i&QS`)MTTwvPo)t5t*Tl#YGWIoHh57x*%V}12h{=;Bj3r<ZR0;#@RbkXq-edwRj_mJpX^`S!3"
    "_n1hn>3c?H7k}ylleq6C*?F)J{7&AUKG0M8|Dv<r{qDyG+^@<q@5hwx$K~wD&f5>4p0$PjScv<v=Jq3W>Ng{DfBF$5^ka(kBPQ%e"
    "OxSNp<Wl>=8}4_dQ)Wf=hcaijA9!v*G7c$`ej)C_{x-%tsQ(sB1pA*;(P>cwa-fzBfHO1ziM*Km0JEqLtfO+yW&<$NJ-TiHA<Bx4"
    "1DFB>rVL+Vz!{-l)&Qng%#s05@+NWs;k}*i09t{L4GhFHZ-#j>fQWJcii;!r2mU3qng*WZA?~qjaRb;)2md1KQwIU_45In(>EnYk"
    "5H#8k%F@mI8V2R?>Ot5?ybc<KGk1V+5H!8n`v;Y&WN`VQ3Y8wQ9Rww$(0*__8gI=W1XEcwU=UsVE<PMwg0&@W5OLNbw?T+n9S#g`"
    "ghp`Cn7k<(gec|Br9pE#F*jupyQ{j(AeKj2he3FaywMp<LN>QzFb9dmtU+)v2AdJd4T7h;XWt+!?t9_~(eh-q>>%^eKQddzkSq!#"
    "L-H(*Awcj$C?eKv9GZizYiJ%b)rMA3NxQNkSb__xhE}5^+3lgVbXvsaq0LljQo|5TWQVp9)we_2S&2iiZ5Y~#@4GN|<9H7SqMD(7"
    "ROCwB5O&=mh!lpvr5M6SJ9L8Sn>BQvPW$ukP&l*I4`GE!-ZWH6Cj_Vs)i5~UP&2a!4-KM`l<&}OAbA}_PqF$A!MSF#-w^hUp+Dd^"
    "93ECCi+qOh>4%Yd4}*dAMPzsuQJp`$4OsV&;XMfB?hYS9=f%Cl769#sW2nq;gW-7Q5atKN$RdVe)S9<)xRR{6Gu(}<KHS4pABMr8"
    "9|n(R7(AL`+_%Gz$Ryz~0+8VsMBHH*N_Cnr{1JyEG9Yh`017y_Wn=~l#%3cc8HdS{tyC(kdc=eg|Baa8tlN*AW0KMlD`X)f*35r6"
    "V#^%1Q^_MaBk=ki0lqqd1~tluN6_u$eBCG-U?}O2!cK5>2@$<Fiu-mH3DziJYwuA#q8c-LmdG6(wIFM6j9Sy>1!qQW@exO{ca1`V"
    "r*e1HjV$ySb;s2lMGbc}n7N{(fQ&|Y*rdBhar=BFqeHmIM}bCnY#x1tC1w;i^XNOOvii>Gd*&y&nMc1<ajCX32`Y7`Y7DA<wR2-r"
    ">13&nF;%=^3>(WB?(eZh#Aovu!o#uUD2R+{FkjY?g+61LBV&ia>Ay2}81<8}Q!Mi_02Nn4#*hh(!O39zwJ}(3jMWi|Ib)4v%D`9?"
    ")~vBMpq*nK%uyc|%l$rv7Kk+&V|S=jp5EAVhQUAfAC-37GKL1@bDYP%GhCi=5vHHi_#`sv%=m07bI@UY9<yDIFJLyR@vRIibQ~n2"
    "am>E)lYp{n$I-`qd(U_QopaM}9Ej4<aS$BG`>330;CMf?CX6HQ6dM?SiNenKTeA7cIO@>jAIR*7<6r5fqjlro$tm9(ELP$T+&(uH"
    "um<0N*WV3v`#xNFL!F8o=)W<W$}L`UV=fg_*!RDVt~;QK>yOL(B80tUxllnA6)mV01rb-ZZVOngXx+0)wYB0NRjbw(Y+beda9dZY"
    "+S*!d-P^jw4DJ#}lDo@=BxGrwzt8m#&JZ)WclX}=j?YkcqJ%|D)d)=e&#F69zz<8*2uwq#t9w!7Z~s*HW^cb&XG0!JoulmE>Osoi"
    "tIngwWLD2WZogFx(o&jQ{TZd0E7eO$C4{Q6$wn5cH?j#G)SD=-gP$5=T0MuUOQ_ZM9_sH{#VGXwYBN1a{j1M3^*JCt)yNLi057U*"
    "QRP)XW7mq*FA-yC8Y|h9CSG~i4(F=r$YO#tsaRGuy%g;l%?BWHcGl#x)*21gY|Ru3Nmgm5E3ceIt@c-Ipq#A%?C7$rS;A6YYnB2$"
    "qCu{!ff)3GObz;+nli+HpKAbdJUUDR38Fiivv~463p}K`#4`S;xs5wRbC>mKrKx0>munP@3vDp#8K^~qe)tz{2cI3<jx01p+lkS0"
    "Eox_4)X}w21l3|g(e^>Cq#X=hNG-0c7OnkNe`o=GT603X0hRd2+MS?74%Y5L{;&OsXm_X<Tf7$PZo^WvcMv3L(c#cy@@bJMX|XkH"
    "VY;US#6<TFGW~73t~hHQ>KwX36v}_88_Lck>kvNcauLAm3K(72%|$?^TLsjNZZ-BB-D#Y??uN3x=<ta;kvR%=7Ue@;Dwu_;7{$4#"
    "svTxdRVT%TsS2l2HH5`BR6&NaY83AHsyyoT<X%-id>DVJnh7#{VHE<k3FoWI6$9w1)0kORhyVr#R~eLt^{n-^Di{M+H30R$qRNTO"
    "Qsq_-&spktt`Tl)E)*lq#o%1I=J<TBH7m&DQZVFPS2q742Uh#SNbX%A1tPc}<aci!2hYU<D~D@8I*o%ebXf;3i-PCYb2${0dV%Z9"
    "HhsXMjP~z89K0@<eZvi+fGLf*;S`W@i-R2EiV0jki1KYX2)=#&88-=d7!Gx{UXwUnn~{v0#dhxH=CHD}++0%CjOGy5r_bXMMHRH="
    "fIp2had2Y2)t=kPZq4B~v#mopfE4;!Ie30`3*^xKT+ol(MiGk|bK5B_v;((`0%HXZ>e~xea;4OG$u}I(;d^#)$I-J}#KFAa<}nTn"
    "{NvxbGXOMjDDG~Wz@1eP_#6ak&mQE|DDm&%&<(oB@l1V&L;do@nVcCdP>w^HL{-T(u&Y6wQ~5l;5v-bcAla7W@*yly;=|$O#5V&4"
    "{SJ@p<u=c^rpDP9c*uq~4B|T~_JBN;jMum0(^)*n_hSo_d5qo0bvzhTBmU(vYC9_VeD>8xJhHILOddF-&$Ia%tTL3JN&bUg^H4Eb"
    "R>8yZeCs#-LdN~fBW8PehzI%MLmOX2k=4`qCDg)C=ApltnZ&Q8$g*M{P8sn}c?9IUR`ZwzcZ2v%$~U9Y^K~H)p@rtBc{Gz-U*mTv"
    "it{{F+J6h=j{sB>$b$t@yq$-aTVV?xcA2Gx{AG$X&F5iS*>N0y0~x!AhlR<B6#fB)-n+oV$YezV|3pzu<uwopc*J8f=@G`mJR#@-"
    "4}+K8FL)O-dGw7H-k?65BERgaPe8Fx-wL9SWA&ZcPh0dL7^JP#_keJ_THlL8t2*idcKgSsN3i{}kG?<KabFJv*ZGBd;NH@H)W6U6"
    "_0WUrJvLlF0p5%H$*d?ukIKlB0zDM-Cf?Aa^sO&~tgs%U+Xt@bp^>FW<#1i7eg}&`r~d(SR}X(mmZ`^*G&@dzoZ=gu)T44_zNo(l"
    "?`6Ff{arnLC@o*>!Hq8ZSO1(vjMHPA8E7{&0;a_Poxj;17(hsW{lI{#sCSeh4Hx7~LswE&HZ=gR*YMKNodW+@Ysg>+^ahy7?LKH2"
    "Kz?Jo8bCq{zG|36Y~dOM!q6_g4IoNCI%xnWc5;Ye0r^d+GZay1P?iAzfcaw$NGGbp46qv>7-Tqv)Z&fd3`O=YGyI7T;ZDN^oQvTq"
    "`CWQpfSbh3!G`;6$`ON_g6G=|O3XCT0JYIZKO4a3?K9B;`{muQt9@bNe54vGPItbo4y2%N5!I;r?ORuka!_>?vjkPgQgEMJ)lk4`"
    "URpg=feBWRfZ)MD)fi&e)9T-$cwCKY!ms-3JLLQ2v}zD!PTs9{V}NH?zhx1snqX2Ltf+xe+Mb$tid-?QrUeCWYFd+tHK(Qz1YB$O"
    "u%Pd2ka5%;WkHi`eqoEY)SSoUthr9HfA_7q#b$m~^N4lpQ3KZfrr4TVq!nc~KnKn$sKq4HZLG!g>Qzt+)L+hkTF6ze>|G0=ub_Wx"
    "k%<19SqmDmU$fc^Of{+&J6<hVb7Onf-e+udEl~Tl7>Tu~YG0uvc&hd-tBI|HM2+v`It1rY|JGr7j;X4H3G%38b&x1dNUiJ5W+m1Q"
    "M$E0Qn}%hzZWe35zpjXdcdA?JlU}z>d1^Tl^ZRwHSht+IZ}A+U&~?Xgs&y5><JVnbG27~(Bz`xz4m&{aA;u<5G#mRezj;P<c#IpA"
    "2VddAMi%m^@oN@z&G@}?*g@fwEyf?A#Az(W{~lm1|7SePvbq_MW8FAygkV+4QX>F(B}K-Q;P<sOqF&ZI!+0736rGG{Y)(9CgwRLH"
    "U&cQG@gpOex1$ys;Wq!BXoMl@2%GU11<zb$ypMKJt`Ue;G0dn%Ve`DP3fqCl$Ww5;Y9mS>$ybdid;T!NXr$JAbB!j{)wD*3V(w=|"
    ">=iKF6hQt7pPRa4`EF_IK@r{=Cg2V=y-k@Ele)wNLS$W$DVzNBIa5FC^7&3ve`?WBZ-VBRF5NVU0u#KZ;S~6Z(KL?yKT0&sps*i%"
    "no!`nxWWW{Uea;X3JSP%&jioa>vK%sP{8D2CX|t~%S<O((tOit7BSm&fr7jXOgFIZs!Wv>+47tT;zeV}m}()5*x6JEFWbYW*VN?j"
    "Hq#r5sBC5qV5$$zD1Vx9$*mdYIP9WkBn%VGiPXWq&D>l0J%_ceGk>JKaF)-<W|&>bIp#S&)68&#H81u_H7{XdOU&z8*mN@xQ07he"
    "+04Sans>04C(J<YJN`D8lB&}R^I-~QFU`N;Gf<{CgJEMv^kM#k!r!r)ui)M>Be^u+#0TDDiREU5BIZimIc6<XHmc25<stU+LuMeR"
    "%+HkHUa-Xl0)rsxej$QoZx<rLC465%dbuu7Ko6~NrO=E5dhh}Oc>=7KoiRcR^P44fz);9SS88&E37OO*Emp{4tELFO>9<b%1vJJs"
    "+!Vm(?fgQ>q0muxg}&_WG@&204lWi3P?w_P0zkC&+k`<BH~5Ayn8HWa39xf24;Mzz)UNx4(d6q>Ddf`jTW^Fs3K`#5$VY!KNEm}E"
    "xL5cP+9s*OIBF7eLHLMNua*hpDd5Tr0q*nD-wG2cGg=TPgJxDN%vPA%0)SF}GlU|x@0x&c;JqJ(%@j6wuCN6bqQVYp+<vF93sx3c"
    "!VeUa@V)@|&jS_0UVxo<3NTjL`l)ab9PiG;A!?DkT7VwT)eXW?dOvfmaE$u*Iw8Q2`11q836Pd&3*{6v!zI9+IN_jhl9F>0gwqtd"
    "=TG4*TR2%ji!M(iRG=*?T%?#c2H^@d?KEDv`rqGpgQ6|D!cA)N&2<44*H24?htxEyOn6Mm-A)KkNEPs}0J8GiI6+H+frWw&LK0d*"
    "4{;_z1~pZ92{Wv(1*}0k<_K?DQKkr%NL_oeokAxU+bc$qVhT;p@DmXu<}4D^fi^!TW&vI_OGF~G;k7u5{G%_5qtTWTf&cDYAr?TD"
    "XMqS|tHFE3X;2w06Q{FuyNLF1rcs>9){Yhz6FXTiE@LkR5zV!TcySHIxBo(1OTKIW7NHon;Jk=V+a;|C{@wG#BKUW!*NVmLb-D;d"
    "-+>F_E{YYpi$FSwq2fMp+eIkpEW9BeP}Hl$69_)D#d21dAwo*!RR<9n{Jy_LfaM>x7k?+;xC-$Piu&ja5!~6~fno)<ls*(8x02-$"
    "K|X#nOhlb_!+h~FWqe;MUZJ?l<>EDJ`_CKkCWY)7D&7LIbGLY#n%#dY-l5p`W5j<bH0qRik5W&RijOF+ktjY!H}_K!(4J4!VkJea"
    "eIo*wT@fQ<E?strI%@TCt;myq>0wb%(I4y;4b*#aPqBs=w?H&fSaFhQq5<9Bh!Q1l=qy^P{kL1idJ13e5bYFuXSC>`Nn2CJ2J*9c"
    "L^p+vm?{E}R+cI%67xI7mr#UD6yIXMdM>HpaOIR>)#9Blg+VRwV+nc8lWHl7{8}2MSn#HrOHC=@%l9Qnxz10Qptp5zsnm-6BaKoL"
    "tc9*fZK=)qIZ`quj@&1;Bma5j5-M6d<0Pn?)DM%=F@FX~T`B(e0TQD3>(x>Z3Ry2oJt=ySRYK4E$q)%DbXl{c-c)eOCP4wE_@Xp`"
    "AX_RS6(6pXfT_BeEsdq93)7`>6gmEwGyygl8zjikE$<+Gfs964L4MRiTCI?ArS(dOLxKch2a~jg{EL@MP*)oKOo9P#SfcbJ1^2rq"
    "?S~6jxpaV<>Xu1|QFI?8ouH(w`x03FhN;qDIMJID;%)a$34pk<ZKbP#y6%^5P)_nX=_W;vZ6n=dwQ31ap*An12h{9#zVwJ4JtQIL"
    "zo(Ws<QPvRG~?zMNVQDYSZZML10__j?w^pL**^2U^bC<~iS(S!J}!Ymp5Iw|jqLA<^p>U!>tuob@ry~8#^m2U*#d}<Uk6JdvC8ol"
    "Sm?|aEn(CqbAts1oE1S9T%E<UEwBMD@w2p~z_1`o7Z&Yf>CWo@v7i#S;+6$#;ellqxZMnEZh@x5yH_lesl)nm%M`SUEK{jTWt;`="
    "?b*vMfc-rA&9ab!vUm$%ksMi;f{AKbOKqFBuxtjp%mSWG@H>{Bq*`*$Qihg|1)ZGDTFZXwqw=>LW|mS5{DXU~w)_G>N~q-&e8DUg"
    "6jeRL0_atLv*k8BWU}1F8Cy`Uxa72GsP)>X7Wi#GePpR-#RDz1xM>nCh-1}@EpH*R_N&|oMr?Vq57wCg==P~bT$G`jGBZUEq1X$%"
    "<xmPdX^_Jy!e^M=6h*}lxjD7WpDTm*`XEV8pctu0ZbhARr(`&vJ^oQnrSLatGTJ7~&&%&p@Wifi4+=1xk~1i+ja}}^UbK`msr&L|"
    "8DYR$o7`J@BAc3|G?sHfY4^(gDPr;jc?kPrlAKTe9h=G@LYMZo{4s<a$H~(u@X>C07MpiK{uDf6d9fn5F0Y4%T&VmN>w84rM8TPn"
    "GS;c?&*Wmox>(*yQLhHcXgE9>Cx5TB8e|A#4qhf7rY?JZ<l`*3qkO_=hx{{s%6+EE=$^|b@h?O+PIK}(_UNSy)NDc@`MNT^@-1kU"
    "oR#lTzs+&-J^JAIUiks}Z8FFYDbRF9enP>cF3EsdXPlIEl-Kl}3=y4XbLBenP24DhoYZKs>;R(ine3*Vso%-Z$^UMN{F1sfe<r^{"
    "Deb(KQKa`z$RS5^daEzB*c)kWOo0!!TUC_SBHJ2B1!2Eh!zrLV-Wo$;-)^%eDCiJt3T1sb#oCbtO|_!hW<@o`infHcJA$R}tq@l|"
    "_1xNvx?CG>1!6MTW}V1tE38vt)Ai7b(z+F;bt{_3>Wfy~k;{LxLWOwyMk^59Rz$8=v{VYMyOcvI1=dAak3$*ksr5PxAuFwqL8Y^T"
    "-Eub4T8*^lH>-)F4{owLDR5_`6%%pR_f{_i3tL!UL*d=}7Ki!()+)Ka6{*tW>bq0Z&6fIkxQ_KGw>!l8#o*-DuY%N>rG7Q0LOu94"
    "hu+k~!LE0FJ+hp4ed|F#Tjs1k17=1&R8{8PuE&ntrK-LHS7==QO-kA~uHFO(D|@|2O=eB5Zvefx9?D$%C)B?Jz6GM9k(YyQeiWXz"
    "#uh*WMwQsmTPg{)DSp?s*2<xyLe{l`EA!|(TNjG|q=_vZ{<1bCZ%?yqa75fY-Zq5dre)d?sT}8Q)7h_^Y~ayeyI`B6%pw~!7=vWn"
    "VhUTd*tS$zbZyY-tQ}!nN&UVYZd*gDHFY-ZrODa0EtHWm+XnI0DK6VKiX0}|wv%ecU$z~T+cLs-K#`NM9m4##Azt~Sy$z_<Bin6="
    "PBtI0ox$#sV*8!q>L=MQV%*o-E+YuOV|&Q{?q-8>wWio+#F^V(QB3y{cGx_ey=MoJeg83gG|=nzSPX?7HSrE_>>V-8_D;&>vcJPZ"
    "zqMy59XWfB5<1$kH}v(fk5={odp<SJP}x7D5WipSpHp=HX8R)C5%x980gL~WJ9boU%L?tg+0f>8SZx~B_I>QB){e%}`pfpSio}Ke"
    "n)0;|K#DK2KSWv4{z&;-;HLc>*^$h3sdX^&_gU)jqt-{`9sU$G^SUEQ87W7IGRYm`6r4835lc}XUk7R{$2U08piK;MbfUzbuN=s<"
    "e>XeOPjX}_BkJfwQTygOu%d`f9ax+#108vk_$tvcmYR+0=qRArqot0iEGW(K2}qG8j(Lg>h2tv<c>Br$sh7~M4oE#a(D8JfQtGje"
    "-zlbLD+lCpU#2+jQRu$Dj{6j?JLTa1dtV)1haP}KMk)W3h6sq+U2jN+<3$6YLaJ8{X}Db*-c@`r8ZwmIwIN$k4Q%+7lALWD7E-r1"
    "T^bgVYV7ld#fs%e!xF{#y<t0bJGi9*vF!-f0Bh>heGNY&n%vU>t--%{G`yhLXC8P&;`L4#g-rR?iH3kPRk?1?bV};|#@UO84qfHU"
    "ROCjT{iu6xm~#O7N_U+YjM>%B_bIBhqZ3t!9mAakRM5ZFiGESu5a(Qq+TGw>sj%;zs}x+ZbB$7Sc0&3jdYbba@;g)P+>Z2ch7*fH"
    "yG_mmH0b^`C+^Kd$DBV?nCWjPw)VVFoM--f7oeoOlbjXQ=S7b55{1k<>%0sZhpWz8r26SS=UoacIN`icvHh+)AJWL&-cI1gS4?qg"
    "$-nJ&r;eiEx$CT=xbVqNjsm-^a`MoI@;Z@za-q&zie7idiE^BFy;Go+`Q(J|Z032Vof4LpJ6|g{Wv)=lE*<4+PGL8mxp1r8KH^FQ"
    "BD>O+f<9oF3p%|MR=Ge+`b_0|hazt+a>42L$5>Z7wH{OA>W(`h*Oft$n<lyXQoGVLSAX(z3~~*mHaGur!8-J@zY7Y!!cx}|3hioe"
    "4MPOj$2E%HS#`{nN6|0-aOG1V_or(TwVdMXnygT^T~i1;9xn7VU8wEM8SFx{T>iwh48^AHuH{O-!UaUcpQ~K!sqdZvE+D+#D|BHQ"
    "cvj;&hU`V{`uV?iLC^F_iR&~4KmWpYMwwTxvy`|t*L9l`rtWdwRlLhwP-gEx%k_{N|9sMg3HIcP3(dZ#dtEw;+P>P=Kq30EE)VtK"
    "e{#L1_|CO%1a+Mg-TpMPXS6#;`4%^v)pt#FC&S(%+ue@ZtUKUNR~jttexx!dy8E-FPVUic%qn-j@@O)Ri~HC;gCgb&ZZHN1%yiG9"
    "sMEXLh16onHuq=B6mb{9w!PT>HN~d(au-8P;jz1fRKHZXw~}w}3->l^T+O?8AVu2b-i0M-j=PjdSM3Jr>G)RnL1hZM!L(J`++dEB"
    "pL3&@@#+V6h0^JB!#+24x*JaOyQjM^k?-iH?t2t)OY45j5)0kXqE4%K>nNkx>z1k0<8rr~+Kk-oeol!i-*vyF79SM4-%z^&!S1&d"
    "<o?pr2<PJg&HZ(%C&Fi%CrX(Do&+rNo<0;>w%3Cz+-tsPJo$FFdkU!CdwCwX7CIJqAi>zPucwfbPLA{}1fs$NO{b!po@H>Jx#3w("
    "?c4SAtUzS7$Fq{c{=Dj0P2r!pJsT<F)Au~zu&#$afN0Nt<Jm<i5K8_Z<t?4$DWkx%OFa9bsM^X?PN6@H_ne_l)14kzl~tYdR8V-E"
    "i5{>D*cQ)iYJSY)sZq8~k3jJ~u6pd?$zS#cP-fFr-Uw<oxzgK&g&g%ZQx1@`?snPR0%7|QFM@~MDc&})h3?@+S8Dn>ZxXc$SmbR>"
    "WE|@4sO-sJB%8g8z35HF{oq9l^K2I{63?goyje>4@69H^jW@h~DZOEYw?DO>s`kD|f$72CLDb^Rc`vF0C1<_wQ__|Hc}GIhY>gM<"
    "l|qg;mtt6VZyqI-Wq9)ua~FBXkZOOB7sgDlH+nxpN}J=IO8tJ?;+;ofGp*i2q7!qypt5Jp^)6B7l6NIVMPzspDkNlhA@CaTuXi_f"
    "NiFv7qp;Xo?@#0_9P-|#=%O6&Q)(7D+^ePZn-(wfu@%j|uYIOHi=Ytu=x31>-C6St8Q8##XH96}+(-Whcl@BW"
)

FLOW_HI_B85 = (
    "c-kCXcVJW17v`Rm-E{B0=-%m0I-$EwSCTeOIv523LH3lbOp#4RrhqJ!C0mAwjItCE8L|aYK=u-F{J#ADIC=Noci(%-9cO&!yXlb4"
    "@>sVHCfc~BgM}4k2RaO5S@x3-Q&_rbV29-_oAac@Di#-xb=bzvhrjF4&YofCI$Y$C9-0onu*A#0!|z<1mDJ%irv;RBc*6;igF5`f"
    "@^xc`V8_9Ggn}h!&kH3hBeH}qJ8z2>ejFeAOk}fc&=ApyWgjmPCRWZ{B;H}=x%*-SyLFi*#<MX0ET*wqc~dN6`Q^{V63)4?S}bSR"
    "PCnu=x28-Gr#Y>8l(<SWKM{A>aoBP3FKIp^SK6_j{8)7VhN79)Kc_S%xd&yl-G-Ue$Px9Esfpb$R8TXE<-gKU_E6^0hphPXI!$MB"
    "R!57dbp@?uq25e8S@Ng@onQx_S9FeLy{FLyRzysrTeNo}y`?nt7tJ-W152Dz*_Ty4yK_9N>)knr`Ftju*(F)YJz1iR=V7e8K8HuJ"
    "e3Um&qaN3J2GiQrypU<kpS+dTU4P(q4*rPwM^>H7;8*M#HHqJ_C`*)hu*|bu;>qEi_DZ~2mH9~G%YnDNB%z$Yy-t$L9z(`S3TV+U"
    "k~)^&H%P23Svo}WF7*kP3}U}Omq<o1uRkK0%H+FOGLQMwJjp7SZ5Sgt%%KNQN^Y<|VwmJl&e@$L^`UXyrI9Q=W=T`f7yG5TOuM#A"
    "jqG`5o3w>#=I7D@?7nrlbTF-qmrh}ikz=JRM5}ZSt^7{9L1?5KNf@QO$#bXlFx4HAUgXXP`$+Gw=d`b-Pnj1>q<^z)>nfR=8h(~J"
    "u}E;11u?sClEt!E_e7RKqFI(nB37ogedt8HEK9tRWea~<j?l>RAo-92`nad8j>XUK%UW4-;iaq(llCv!FnZWo_7T(H+hucEwk%7w"
    "fgL(@mu<&Sm@jK*#hQ0zH`%j%hwLs(PfwTq$;rPwk^8bT?K62GYdd+%lWD7$Jcos0ro58ri#mBPw$Gd_AH%`5-^wR(aL_mM1+3B?"
    "man1VU&^=8Pr33vEIywuKh3I!I{6v)R94A<r&UkouURBMl>f)VI7uNF8ifL)A`zl+B$opUC*n^P&Zu&MxIx?@9uQB6FZxXp&!WT6"
    "3LSkTQ)G+%3jBBlez>9&q%)+DB7zjvG~-)E9Yy`BXkxMXkfJ+_ksB2Qn2xMcjA9|3rI^UHH9|3yr9<v27SqFA#Rg`xi()^k1I{VV"
    "vPbMb#Y2`<R4S#kHcqK#p+BtjX8DOCWjL!AuTiG4bhlKQ&ayQT$^xdWe#&y@e4%Wi5!;pT(B4Yr0G1`3R}NwB?XDcjlC&R{W2w|$"
    "iDi4ztenS^^tsA~EGo^)&q$W1TtWPyawXA2<tp)?@^cKaa<ynzt`V)uwL+u(iWNCY$_-45{gnIY&R*sBG$lrPl;zLHDbLUpQeI;*"
    "G*tP3*?+C_G0ixvA{I}2tL#|TeVEFXrC0l?B3R)#P!&TRBUIV+=&`DrX~%U{4N0x4F069QR(;4~R)5tTws-SUEn&%mC8}jq)j_q6"
    "cKoT@Lb9`}uZhg6t)gAEjl^u#b`*AqR@F|SQSGOO*{Wkqj&D_GZN>8}(iEx(EG;Zky=9V2wNtV<)zi*_m2q0T7<OIukzE1HF72?Z"
    "VfB$?c8!?t?sk1xSsY{cF17pFO=8}4z-|g{dTF<Yojc0xcCpNVg53dn_{8ow+sjAVU1p!@PwlR7QCpSWpX~ANHM@VPM}gXoDfg{9"
    "gq2smRO{%SKI%&PbC9}*d-eQK-JMmtFRFX6U6*wA`y6FRQjcM~za7*wIO5*#>bdN6c&d6HJHDBzUddGRsrp-%4EjX<BlE@t^-cP7"
    "p!yC=h}3VG|M<pU#fljZ?4d@#KWZP#nUeeV8a7|+X<y9|Pfyr);Sk3^?0d5G)ouGxtbVSvpU$*QZvQE>b&maNmc2b`zm;Y$vj3LD"
    "Te{dEVCNpG_J=rrS1<eXtUj^8{xaKVrP}|^&V}zfI5MT)bnwPhUgUu3C-yodvfIUV4p}U(-|tY$Vz<<xj-*8n^~5_I%$P+E4WiA#"
    "0<l6GAx%Q#&@5UV-l5b|hXE`-IL%=&I~tN4U`(#49VW0OVWq?8ENQ*(u#riub=b|4hn*buGWQC0I6#}8IDF3><?3*oY06`V$1JPv"
    "<?xaftA2F&kE*siy0BC6CC5;1p54(gjg==G94px+;HhIH$0Tod9M5s1b~?^wq405B&cfxs<Cm;{Qth~lT~k*%9%a`)g^s^*P}e?="
    "|1n(&adM!lr%pah+ZQ^8vt<2ECmmPhJ2(|#N?&lQB$=~Q4JM#dEmWeDL9{s;g~rLmyyS^fooIEc$C(+@z_OhWoVuXYmGldpx}ne="
    "(gV^H@(yGWhYtPSX$VV7esO|E(0uPS+4l5lxbzWZ20Q1harzjgnUGnK1?)O&uG3<=JHlx_iy11X-Lz)0(;*fg4Rkur((xyqek3v2"
    "=_=dR&2hQ|Bf8TGYw|BUr+--4!OvO2!9Bg4130v6vU37Uo7|l>^!qyJY}m;D&IL5u#~F+A<ud0UEbn{8xj!q;R6CF2==y`slc5ou"
    "r%*_#^HkC5JPk5kXq@pSoo7I1()keQ#Z3RYIKzB>NzPx9ceL{^^62FZEnGR>`8$%{az2Rua{gYlJ0F4^#v_j4)}y2x<J^w!bUr59"
    "oR6dC1g@OK@f74Dlx;WXOQe16{2QxY4tKswvA)iaX<D%}>~EaGMNq;T7biN`#l@3p$!nJYmT#Kp5=5u|bV+1o??o<!R2uA30$VL}"
    "F*4m6<kG~l{92cHm?ckLMzXTq$7MXrP3K&uGu!33%wfstpIw$x^+1;uEI$0tWi@f7%Np^<Wi4c#Xm?pp>isTX2#w2Td=-~%tPJvY"
    "!H;zB>vF_aag45?ak;?C_fEOoW5u_9T>fNH;NkL`zP5My7b_*qm6?)-t37@7))nRC2v-jlFCARHST@YlHJByuFLI4yS<Nk14Rq=@"
    "*JNgSA6FfVy)~{_a9s*qJ5ky#S3T2@GhL0e+vM7n`aN)chs9UruESXN^CH)Yv^CsyI@_&ubX~?0^<3Al*goK`>keA5&vh63OfGc&"
    "p3|<#T-!<K>iQEsKID3fWs48GKBs~zHw8PrEpu~W$Mel@ksO{==N8X)$G>$;VO2{fw`%C<6t@PJOvrNU!D8v}Ztt*St&3Y97F`|P"
    "hB7Ucx=mp|_?z1-TF~FEjTPO7yM4l9kIroo%Y0nj7IUEfU$<=>5t{3Eh*hhuyPackAkXaviwy?1hp-8SZqM2NNvgY=eV^TQcW3XD"
    "68A*v;^3afJbAEt5lfAC+$*3s_qjJPn=ZI_Wic+!{auobb?*z^<KB-r$o)M`Dfj-Eaqa^|yZb=V>OM$l+=sBp7~%c_E8K6oPhv4W"
    "-yK@vW~}=n>iXDyEeDTIcmINA6K1<_qXjYU->`W6o%?Z?q(-{`#462T_di(ivd#S=tDc;3|BLzV=N?|npH+H<vRE_ABZ?(8pLis*"
    "Jnd7DY<3k-JW4sH?6^k@OH@xhFy(IU@fgZ(HM2ZEqRU%6X0dp*(_;a?tw$S{m&YeU<FQb*dVC65L}Hr95)ubJmWp<dWw^2&wV$zM"
    "XjhLFG`!8@3;dD?9y=&I#^W2Nfh8V?=)zf#lQ4mgJub4OOAn7rbbFx3Z%m(W_jtmJ<Y14#m_n|3Dwtk3dpfcROY`(*zPHFTlt#|-"
    "Oknyd%`=&$>32QzSaGn$vlu<-SxUjbd6tP*&kCXOgmUQmp{Ip8SM6yf^+wMgEIG8qvlof^p1s8z&px8v^If#<i?;p9F4yxtRP@Km"
    "0LVbd2$o&m<T;AmFMCd=yy2c7vz_vH&o<_7*LW^rQTLlCqM0{Uo|{>^a+>E(rhZz_11y$Adme>v{Mhrj?JJ$6m>)fVz-xZQ6Hns}"
    "XHh<f^3N>(S?774d~}`{i1vD3M5lUQ5^bKpK(3;}HTtBF=XHG18>qO6yM9IGEy!I;`oQxQONu6Y{>`GM+Dp!|uz$Q9Ssm-|<;(Oe"
    "+{=$t3%vX>R$c+(jaQ)1cm;`euV5TQARQrLB=77Mj*AhZ)hiMgqi~F-f>B<vxQa-p=3}oMa?bRsV7VQ8nOSzMr&o7&TeR70I8%k("
    "Yb>T)AFq#@uJ-d<$W9#;UR&7ZhR*97c+3;Mj-vBJy?&<q<GgONS4g|p1Gc-Q^Loh+r!u`I%s-9uwxhA1dAl&L7~$>D%46?&$FO8o"
    "mUl8cO)2rtVA^}uJD;Wu@`isttCM#ZmRxf4ewP(dk>35;dCo}h;i#G8JqhmQdGC)|^vd*J$nwW>?^W!=m%TTzGRy3}kChWQd4Df7"
    "-iMjGDZQb?y^liLA;%y;GCe)weVQek`gvbqyFuaJ*XjNf@7pYI5Ac3KA!ofGiB|8&X!!yGjrSXNO789>*v`+zM}-O>L>~7q`vkGq"
    "qZK|OBx~|XV(Rq7Cxvp(`xLN4`dObc7C{o9YAkJ^T1pM~F^E<lSYRIu3(?o7k;E{cCeh~8g6giQ?j?@<^uZC6(&s%0=A#ehqYvhz"
    "&tQ^=`wS7}Gu-yH5hS90Mv6B+qeQ#U`#6rqBgTjdANVMVPkm<79ri&?=(@&d5$;_KSpr!KS;o?Z1ARV2X*Dd3!e>1m@P$b6`3f}%"
    "y?i!7Hrw8{1%<7UZIJCE(Pt-Z$@V!!Ta$gxGL78gbB$^4J)fJb%=7hm#VU_dpSLW+U;D~g8a=?*hn0IL`o=MzQu`*b?9M6Qbm*WW"
    "-&|I_uk|fws=DY~$1+QZZx>bvy7<1s)U?L8FZ^6L-(l?V?*-rSthm3xcdpH__<l-}nZC>E*TcSFGRNNaJ;*Mv@B1ESE?n(<k!6#g"
    "`Ceto-Vc25vU=nt-&gE3{H!0bL*X7jdv@>k(9eUN20!!jqq&FtB3V|O=ogF8^-E?Ec*w64ONzVr6^i|SMMC3O4$(s@AyqWCyPuil"
    "3cm)dQ9p}V>}N&i`!(7=ny_O1nnk-`i)i!fB3k`0fPOt$eC_7f4<!trUw;wlH<)Q~55FPMj($Tab+6wr+r7iZ8@~}~FcP<p!maP4"
    "JdTC;*M5^wGZ``k51z`L5aI{l#SgxV-$F9B`$5Zo?Dsi~;`@G^;H+%-+r?6s(SAoLyTI=<HP-vxXS?BXehA0<PVtA^(Dx^QR~7@?"
    "{X4RHVXA)wqPm0rfH1T!{$=d4>Xv^sOE1X$yHn#Q{=Haw%)$SCR=!#04+Ntj#eXq7y6*R1%CfVw{kO1cbA|r_cJK3x{|Q#E80Y^Z"
    "eR<gbGAr)x^1nrjTL0UmAphS;e%k*IQMmu_=pX+-#2f#+w!%FU&;9R<Hvd0GtN#NW9}12CBM4TP{}Yn_>i-lMo<W|Y;sxX-<Q3#E"
    "$ZN<O;pP7p$G;)}Lbv+=C*A~f5bXg1M}n|u3y?sh5SeHVkkdyW1|VV%K*T&dzz!|cxMGi^1H=(!C;BKZz!?P>G<Ss{hz@YKwe~;@"
    "PdwWTM{ki4;DZak5I=}NBmfe~l-4I8h^6!80XZyvwk@ETR1E<oxKv82UIFEJpq?l&ppqmv0%}lgB58a;3)|<v3;@*ds4@UB&4)Pw"
    "^Wg~n5U`4s4H*F&Sp924z%I5w{dK@TmN#1h&a(WErvbNFlK3Rx9^3hT9Ppe~MOy=bckKT=FoNa5=L2I|rT#Eb$BIFDft{J(_6~&N"
    "dB0bnnV#+q?8&@0Ebtw+D?AqXE-N>W4(!KyC6$3=*`eEaf#X?yXlUS6>hVF~d{&kI6bJ{X`}={L;T`=Pcz_)adj|f%{IVtRN2>ij"
    "@G|_OuL7TQ$ooqI|Ks?E-a&yJShgrAm{or?1troN_n=(*rbiH7-zP7qn&l~*f_kxQk8VMO*h4xZXdX>92Q6Un-5){ASoX{NL0j0V"
    "*Ka{PS@eAsbdqI~(LwN?DKqFLJHGxPSi)*)NwAD1r<{WwS-R()U_X|~?*}Kbi^G=SWbRb*Td<x*&tHO#Y<I>lxRpyBHwF)3|K~e`"
    "Coox$1<zu>{%i0ecHJ^N_)At)&JW(iVUwN*A7U>>x8R@P&YcMU6|vI#;6D(}1V6wRNec$-@>kE04lJMfPl%M&XIF+eu>1Y7A&4qH"
    "cZWoAV5h8*Bs336fzqlC$!Bq*IHZhy+VevyXxG3H*sLdSLb@~Oc!l)C><@v1mmJbxw1o^1ts(I5Lg3$p455nrkg=?6c^&cr(}`mt"
    "vsh8FFJuY5zbs@Wixsy*wlMEs6|$G*PyPsjXO}1qfvvhUBjgr4^XZV6oR~c_RIsu(I@FsLPiKW<3G7vcMlrkm6Pm?NQ+1(59IE*="
    "w3h8=Z45QDYI#j)FQ#!Vp#xYfn-~fe6gm<z3IY`rI+|#C=vcNJT^b7L#r#nyyuOAZp`S4ATO7I^4PZ4wSCIH8bggI&T}S3Kq3coe"
    "1??OV3V1BBE_5$TT2_S~r7q#2$5@=a7Wy-D=F8BlEIVfiy$b{_AQZYuT@w0=#riv;Z&=+jqN9qH3;ycp!1Auvj=t>p$Kj5VEa`Zx"
    "V=60xOdT_*({~-SS^2fJV=?u1>{x<WcT~qpRyKNctVOWZu@Rw6#~#eDu6FEaD-NL5F&)RUOWdlC)9K$w9pN2x*wAqyOQvn__$A`b"
    "wH^1d$f@hNpQ%va@hHp2jp=xr=1=bkSG3Ks;}v@EQOEmGnyQY^N#8S!fMxrJ$vCO5Q<wuQUi}f~#ENI9!n|3c`zQ<m@y}PnqS$eB"
    "SXc^6Z|8;S;Gcz+v&PFMOwW?Thr@bP()O@1>^P)X*hj3m8XGo)#q70Vi`hxi8n%>O530k~vvaTi!T_Pn)`xx1P7YCFzq2w~ABK3W"
    "rE3@hji#AlPgx!j7A`o%<P<LBplQp(?OD0(zi=mx*|8}c*lx$c;r`q>e{6Ux+pk?2o&i%-60T#3+syEM^kH}r%YvqdSFz%>LwGli"
    "U-4h~K-QnB4<F9%IVZwrvglkBK1;NQ&lZ~SIgq)Kd64;#PneHi4`0O&<0`{HXK!;%_!d?hjN$uPl5`;a2<0vbM@Srg9Jil9^ONlG"
    ";EV8|SbnrI{5nexs>2_`jNb@<!}7I#BBV^8%!-h))B5ZPM|RQt8{y3EjyVxttk|uI2nN3F91+4Ui4P)@*ph!OqKI3)LLy9@zU6L2"
    "H>NjlBHjg(^lijw_Kh(_jN$ZOmPWL3{Ksw)D>*hQJ7P6E&vS`bBQz0!10&W!FiRs421k4e*}$&u|3$!V`n5#BPo3r(@dK9Dq==u1"
    "rbk>5tr3Xh4QC>LA$}BbS+qx7LDf~rHFoUZ7;&BCdm`YHN8H4tenmB0@`&3IsI8e3BJQ)Y`?-k6?BM!u1Y)j+wGsaUweJ;)czs26"
    "q&-Xf{1EAg5MpJd2eWZ%qz_By+=&e1fV0OVHLU16GE&R5dsAd5=BuwFOKDAq$Xcep0g?51{I<v*?6PNMWIvXjwnid6eD7i8P|+GW"
    "OlTs9Lq@}qof$cX)%vd@r?6s$HgY<(jf=!09-k69TeL^cL1T<+<UCRhkHoM>E`YQ_K4I0Nd6A1*@+L5HDWzVITupa<A~!M*FN@s4"
    "Vq<pX9+tfQC=wv*<{Ocx*rnI0$a5?ipoxUr)xII}S5{v=9C@2|SR#MJdw$1z{=j4J;dr0y&qV%-lSfd5k&jXHM6^XdMa47vFewt&"
    "KJo=J7}p|SqWTps!`?^2-bemR-<^(<v%}ebQRp{WR+KOM<s?T1aaiMys2ElakwnFbH&O9I6O|y^qY@FkL?wyVsAN>6kmP<;Do)Zc"
    "=Z{CFqm%*B;*t*9^k`HiD^jmU)w4&(@1nY~+istzzMPg@88wE*m?Kd$Xy>O<b6M(H7`24u-A+e+$v)eUNA0%_O%wpE)O%5<*mqV="
    "6r#92??qi<$>#c~d+hONZPYX7J;S5^rIa4g%u?OFXf;bNQ?vsVRkSa(Q#A4vXR@OsSw71@8h-KnTcdNB3a&+$vg4}Hqw8(2h;Cul"
    "?u+h8tFA;31fcpjdIT#knWHCh#}{8kf5g(iQljUv2t6A;U$jPJ45KlI(Tmw`U4HaRR`x#^y^fvK&!S=PnwLgz#sEaamyiA$jp5Hn"
    "@4^5_?_sA)-J`!__58Kbhiw(7m`4RgpJ)5(mC;wpyD|DE5V7drF;k*3l+kx_^F7fXeIG}RX7mHdBkElh{fhniydV9y?Ir(+w&;Ix"
    "{Xe0J=|IX&F#-i*$(>#?jFJ@5P7EBg7zIRy3O5{)vWS6m6$8gA298xs0N}l!Vgkt$7!yXS8!_Riix4kj5TC}xpd61S5tG6^GbAR1"
    "a$m)0QJ;l+<aA<?+K53OaI|MkAxcGvVPeWCBPgbxwjPUVp$kJ|fC2?;W8P!+&K@zNU>jm4Q|}*Rkn4GIB&LlWng++LX36&_V>a66"
    "e9U%4^PVw)b+y?shgs=$B<4rtBe%w!2eKhzt^xxHh`Gh~U1rAo3G)&2m=xz@o?@2AJQM9P&mk}H<>1D~yrQoAV--k*wa2=$YQ?o!"
    "Kil(TgPAXkkBw!@)Ws&UtD-el%j!9kV)KDmJ&!G7PX8^ooK=yYu_h?k*hVa`*d|g8ifut}$0FQ_?at(KJGM8w`}B%MtQd<}F?I+9"
    "20iwDmOeNbI~t|2B0Y8-j^o*(%gNXYqBVB1?RisC1@ty{CiCM@VrPlASZMxO=!n?4<d7N*)gQYMg7`5Ov12S^$5>!HvCAnjBX%Pt"
    "{t&yF#nI1W_hK2x9>5oo#2$maj6Dte7ki17o!w&}FwHi^zQpILSle=rvtxCaVR7~>$=ea<59}&B4vyo46LDB8zAxf5xHC@6vgz02"
    "N?G=4Wn8uGo_bbJ=otrR>W*DpUskS~A2*nN1760BVwub}ZURgFSH^vW*y%{zOj7<AHw&m*+-&IbxH;lY++5KbH&3+3VWGrfp~L~U"
    "id#ss_v1c=mmjxCw8bsP)g`!!pBIOp7Y8>dZiVgQN?ce4`5cW_Q$a}_3`!gfO5A!X91`~hYQMy7U*Wg`$Bhs~&T*Sbx;1VKD!*pC"
    "-}c9CMG5h9+;+$g$S&sWzv9kNa$($6B+-_~-C;$xEbcLj_WALIx5O)0<GMTEou#H@@j>jgba#9NOJ;13PY2lhPkd*#OBV4paAb?)"
    "%^dOKZ9FiM^kwm5m{tAb$C3JKJk))lDIWRufK~CIvqzXZeh1rm?Tp{WeluUiw=*r;5PzOk!z<!{Wxsp!_=n7O`{Ln`_1=^qW%=Nr"
    "671MD#Ua55uRWIlsLgp^0$zUQOhPUNpG?RTZxZq$ogke>TS9@*BovC)1jNn>rL3N^IiUfWx2lBh?2utf7|gPb7ZZk(B`9G$)1E5{"
    "(^%1Gd;+vrO>x2s_Kd!pu%4y!4kc_srtxaRK4wdJ!a25E(ktN)<g(Kfo-pYrCknW$M-qVp`b8)D(uW?2p+EpTCTdwewJouPmAlU*"
    "RwCi}B+)?iA15}@`lpFqM0;XaYKcqiMuAR=NM<CqLXgl%L_#C6FH`i`#KA1R{37uKx_&QlGOhY7aVCkM6R`*q;r=ATP$psxB(_od"
    "fW)PA$|>;+CWTw#Mk<d;+{Lu>tHj+DdnU2n_I-YUV!4%g)^>h_l~bb<A2Ds5oA{K~FP9|#$C6Q>B`MjZ$Gs#(<1XqX<ZE6mN(y7A"
    "0Bce-doB1XDUCxuS)YWYapK9OVwS0|Ce^UxVRKR~nMWiw(6gu{q|MJhP6E)7gq5H44p}-R^<}ALSkhp`Eb64uEJiF!`hca&x+Tpd"
    "4~L}Lv@$DcG0iMWTEjf<WYPu}m;OoGLET-GzG1g{lB91*LP-Zid(wB1gLv-ukVAO(N#-sUNf*i6n)C}PUngBAu1&gv06yueXiK_="
    "*4F`NB*6<x0x+2bU@{3_P|_bvVRMpR(oDCcznS|D)d-SZ(jX&XAEuFrHyWvE)j<7g5Rz+DOszj@TwoD2uA)ujCfYT&xLf0a6Hm19"
    "f_S5y4~~Ag=#TpYPzIK%34#QZ_s5zLBu;%b=`6DHHPD#>uQX*Wak!{yWQUeNG=MX{j@BSw6-k=+0r7-t=5olA;hH5JG3QUsYPNs0"
    "MYEX|T~BE+n37u>0Q{pXG(WJnyIyma-KPxFTxb7p>@~k5`(CJl4b<F)+=JYQJYwlju9_DtG0xDuX4Qi3n!j1{VO}y)$weoVkxI_3"
    "OLqHzIe_`&UCHnOqhBP)vi$EE$=MtlIU_lb?OLLekqJMXmJGAs$v4@;lBr)OH?sUiT5=!uiCLdKoP$g`$zxga)d$JrL|gKBp-G+q"
    "nFyK8D*GeJ)7Z|iIe9*dvDV~;tbTWQG89?zGSQm69C-Jc<j(*!W+r3i7C0tvWXZqQ<Zb`2*~|3bqvY>cH6|nZFpI%2lYfMp7?=DD"
    "?d_0!jd@l?G9U-PTgi9v+Iuu*Rx*Bd@}JD9U6Y@XU1c)hnq)X{$$)5*|6zV753#U+R*HnYqf%tzO^RH!r@+vsC?PQRDQZ?;yqN-q"
    "%YmE}H@qaphhwK+NC~7sZ3;#-1%|-2S4t>KVJsdlNQolZ7b!7#NGu)@2Z5uPl3=S$w7n+@XBtQ<i%k_NIV8zQ$px~Ok|)|yI-xZ@"
    "fRs}BZhKN{S-R!BlsaN{N<A(#u<IND6bmj}A+1PiMWrD1?DIiNZ=%jAePF*+-o=%^cu+sQ9%+G;{<v>28D^%81>YoPIvK)KU{F#P"
    "utc&U1-@4b%t{JuWy+_JMaXqdNLfX8Q&ZMJAEa!jFJGnX!iC**{o9mpP}l?63xW5w^tY5FWd1MZ1j%NkoF(UODd%9iQhpXUQZC>N"
    "T*S*SL4HB&D-f)|lp8p|i6erKlv`M%DR-g2Ql4PVMx?w!8-TEq(iEU%DgQwJ6`EA0z}>0f6m)x@>dbV`DHTpvss}sNTT{UlN%ewY"
    "t)==?Rz@ly1oigRa45pmD3WhZMLHlg5dyfwB~>HZQj;O6s7QmPldK>$0|hOHBsEX8roshFEg+JomZ4cW1gV(R8r#$ANM4a@Moj~n"
    "S(rXukcu38Y74G+#St0j)K(mO2ughi$6jcOVMqm(nhNwgb+AZD9RiOo6?jD|+?!OmH?0#=$D#xmAYoT3TmVUVD&QWc1*r?@a&zi3"
    "j8*CeYWO5|3%OrN-3pbJx=pmFZpYJMic>+wNCgm(+&A?QhAFk3u6U%LVKE^&^&)+JF7*;|M(Sm>f#RE;iU2V68sr8lZi<bmzoO$)"
    "Z(**a-o_XG4Of20l}BvfDocHeC6M|YRdD}O|6$RzFO6u_r8KZDR4!@ul+c>yAX?KLS+#LZnhRaOo#sihgK1ECY2FZjlAlWpApiH$"
    "Ld5a3P|=na4ndwKEmCOGq9D<zkHawmlE@%MrD0&wlF=dsH5i;U1UqS&=&dwFJZU;e7H-ML5e%TTT;|H!G&sy@`P45ct(FFVk!BWe"
    "(i%icS~F_F0!Zr()%8Q#5UM|zHWaZ`8c^%iX~XdrKt^dJ@$?UASXtUM+FPAA2f6GiX^ZLTA8D&e_B?I9pfu1Tf^*a0KOZSb0~w`5"
    "pS0b$2Xj9S^FFPe`QfcJgxS@_X*a3tLE1Bx{;N-yA!D*GUCH*3e@{pFf97g>B-u&RqmV02kH+Yw$G`-o$J#y+_@&1~&;#k1o$0VL"
    "elya+E&3rpy@VC27wIi5Cby<{qc1e+{Ym?4`Y_7(OP@f$grtLy82NGfOqNYEq%WlNlhc>8^oObG$SXulNZ&vuJJXTHGyIf(gr%YO"
    ">6j5uAEaNxeEmKB9@F_N>96RFDg7;GONJdDmtl{Htu+I#{CC!j2$CdZAe)vEg_)5N&0=MTj2Q7IBNhS`mH`!(fv=o_LEFALLrXi-"
    "GGMoE{hFa?>A4RxY5|&lo?#}B)Qs+AcF5>~3|>Z0WF9i!AtA}=WqW9E@+-^eBib_Fh4jTUu|P83!x5R|jDe^dM3%i7gHeGvAY&-0"
    "4rC0&+mUd{7=f!uIAmb;WB_nHFUy!p5C6%S$4)&$G8Tc|)hS~YD@N30Y+{#xM`dhh)zO0)@W@Vnn{kls`Yp*ox@CQjjGw4wR>mdT"
    "ur=cv+qqX~+^0StWjto-+UprFz$eRO7LnsKl}z)JG977pa;7JVU75iwjru1uo(7!DOd)YEGY<f#Yi2njtWB9U>=3&kvzg^_UuO0K"
    "YB(@+AWQQ~Ge2NQ?bghX*tvdE<{a=x7iKPk9bb{T7%MV!iFlK_6arJ137<U^&}8OHmN<&c&8(W%p1GYJeY<7?pGrQLd4zdsP39?t"
    "QrVejn6@-zo+Z`Q%qxH?GjAimxH$6<mJajHe9gYkPh`TH{n<+^WBKQcwGO}!=4*Y~{%NY#AK_DzHk4&2j%&k-Q?(I@7@M_`>>7Aa"
    "i*>1uh9E}OCa^s3tTvTB?DlE3B1@}d+0$TcmT1*t32Ko5YtGezf~W0Fy?wPXRN4v_gRW`~EFG~?Ys(R6>qVOuv>dGk_rOePyMPX~"
    "SKEz}^x9Tjf`ZicLUmu}rZ?IFwmSy1{HB+7DD8I8j=)uDNiDDp-znPhEFE(~`vK0U(TcCNGl|l)K>4(@A%K9ipEA|`qFsv5ueGa4"
    "oYj7g%C)RGxlX&DL|^R}n04AO#Tza1gIYv6+D-TZn;~0J-iG=e!lK=cYkRTGw1+_1)c(Yhk4m%`NP1Qa<E8xt0uW7$thV+Vd9e06"
    "DsG?x&Z8ENqxK$brS^&K_UDKT0<_5fXc0DR;aX^c25JALxIcBs^yo-Lf?J}|Ng*-_D3Ln&7CJS_Lv)T*xnJi+(w91DQ5`S^9TGOW"
    "K-zL!2meBc?6(ftZyh`gT@(zWE?%_huo!iTw0My&nL-kD(4M+97H7(J(4V?YoI!o+vgpXWx@_81tAp~?<w9WObf8b_3TVe^U8(4*"
    "L#9Vp38_M*2~scS>EL1LtgwVSBnxwONb>5SS9NgRb=^n|)OCkB)FB$tAsW%W11g%X7ttAAZ}hef%Uk!Zt<aYo3UvK&_8v)HbO`Wu"
    "$RFsCKhPn6pc`y!g2duI-B9sHHw?7^0d*LC9k6`e7~553>1)pE#-R$Hqi%w5*I^>)CR3NuIz<0EME^RZ7j;N4>OhUseN58dbO@l$"
    "y4hG_x;g0bxe!D_I!qNE0%%<u$*1Z*!2=iKYXKI}Ekgs)J#?QzR^WV<t#1)3>kumIfW7M0Q^pz{z*pS{`pH?h5e3A_y3G)PQo0?K"
    "KT-!%tb>Q7gJY!I2iXt#7IJ{)_g?D|lIRXYkiFL-d#^+GUWep@V+Y*{YTKqei5H)O{D5k(EOci`{-+K!3ms?{I;0=$^}1_RH(mED"
    "^{CT5q0%9`=cMq=k}=<C%d%%aFg?qQimS4aP^*s3iUK=oPF5y$d7PEad?_ibl*zs<s}W`@t0#HqXAK~oTh>SlFUuOk$`hTkrZAnU"
    "$(lnI=dzGbpENydH{$OpS>KTR_N+Zn;8}YyxLNy<5zX3f`}h_;n{`06Wqk)Z2tm}9bqIo=n016?UuGSJ2bk4v`#5H6dmL>}i1w_L"
    "IO2C^flZS26J4I2b&EdSp7n&*cxOGOs@qx5;QnSk$Eat)@5p+IJAkHU{RM$nm`&{Wecx;qH794gfUtEr8(KLw8$L%iR!cU*tZZM1"
    "Kdb6L%SK}Jd1!Vx(NEbCu)EojwvQ;=M>N{Rh_>ul2t1H%7_@Axq3lHBQ`s8vCL2yjb_xX8YjzsN=4GejYA$_sHoE}Htqa+eh!o~$"
    "o8dU?vMmUbva-9d!_eN@-H_?(lZ}vV`uXhPlyNP46g}veJpr$oNFE}4HVU7xq@W>tEj9j?jj-)rYxaIR|84enWaRAAEdTFu_Ic)D"
    "&i);=UUl{p7ET%2e}lUjlMNSaq-#zG77mwk6fB#+I>(chx0-VTS+#6JP6U}=<$!xqEYC?{r@Y=d0N}%}<>ZU@oKE!B+MLd!HKzbl"
    "D&FLPTa<&fo>KwQv+FwvIaNrd7v`8*el0hr8+p{`bjKwC4LLn<><>fqU(P^0X%Nm3iGFz}X9RJ24zzO))@Tk=ZJSQyjH9sP9IVeA"
    "M0Pn7(fR|lo`f=%XwEbWbI-vV%>gWtGnW>{=3q7EU?t`t-pE;mmf&{eETvD@<iG;vtgt<6B?{2uIcr(A+>o;lZLs`uzQlm%K#AvU"
    "6rnkLP<f1$89C^*n%z0SiS;>ma0yOq4kFzgM7lYM_i`R#KIXilFhkBi#EH4k!MVV65ol?0p@(xN5V`GwLcGaEpqHzH*r8GlaYCIl"
    "&XHTsbtShQxk#?(dWp7N#2UGnaJf*=xqjr5m>WoylX9V>bAwR}9i1D_;_CL?bfz+6ZXS7jl3Ppker_YMv(Ix|S>~+H?FZ(KeePtM"
    "XrGI0+MkPZvA1Kx+1ypQ`Ev@e=5EH1&D{c5G52eH4WMwj+wg3-{<&ab=R)7)?h^7`IHbAIIk|hOxKHjepfo#kZ?OHDyxiYta8d3{"
    "^8YzcM$)=G@O(xT<#nWw-pdOo$4+@z70r2(qBRewbY8T0lLxDx2L~??EJ&J>*O?{TM(35$7vJO=SYr1guP>&TI&ToGdb{L}Wku%J"
    "yh-d48k0ANc}`y5O0w$mwlVL1FK<69{))^4);!xg4-E02cIREf$mU&xchW2G9!vgNocDs|dmQs%9`j%x^I#tHkSxi=63+uUA`f9-"
    "9>TsnK=An;m=^ZPcVO<DmLJ9G7t``%DCI?dJlXr@Cy3U3IL`S=qAg#8GLk0w2psauShd41A8y${U*@;coyPngK#_~`dy;&7{$M!S"
    "`|>~F{K5a_&t$vGpYs=TwE9v0Ms{DN&ELkcbxZTVXZ2Tg`G)}7$@5PGm~qO#MBRh(|6tkRm-*Paaq(Oy0^K~MlLM>vF7M>ZG1o+="
    "6n5<LZl^q!DIGi2vydI{)Qe^<>ofr4o!#jJRwj<`giR-s(oTzP$YQ6J04z^*!d91Gk9Pueqkq`x6w|kNI-RC0WhYR<TSO-S&wmGl"
    "2%*T6boOGeLxVa8vGbW5oxvmCJh5{ojq>l@iD_!r&ftR=J9O^CZm)KA?h97x_nk*`WEXko4_WR!w(|^5dAq*zO!oWmW#^Ub{CH&N"
    "Eu8XAaOdx-`-h#|;og^YhOhIBLuXKs27cKY;h*|O0UVM7&;=HKS>R5-+X_6v6^$ssTrUWNXxaTrNC9?ARpu2Gl5|2rv1ls*W26A8"
    "r2y2Uf@(yH1qN2^Y%hS*2S#3ZmSo!(^kVjSRM4M1CKe2(<sJnSIo3&6Fo%}iE<mUBu@-#JF6VzNSj*}QjRkv{k~S552cq?nf?sS9"
    "X~9kK3sx4~X4%7pf`?Fwe-*q2Mq1bb=AaOZxe(4&p`8s9E%X3G_LD+iprM7~2=NM|fp!*RT5Gx#X4x>#!h8hFg|#ekeo$z%VVs36"
    "?2(>Pi2Wjke;1Af`L4L|V+_r2h4a|!vo3`|LsV4w8OwKeC|oUC3*i|Qg5kS-Wg!sX<&z6{fk#((2=M=<!V|V47#UYv3(vFH*ENOr"
    "sA_KEBXo1`LJ+7=Un&wT`zW!<g;fq+i~QIwYIPAP?~-0capW_xD4kq&McDZhTZEiYkq(k2+KRG8dlCG$B80m|`Q&)F2>QIJ02c}&"
    "MYvdu^Ac+Lsi+h!jMRBV5$sZ6W>KI2zi}8SHIs`bV8=mJ(F|7K^DP31_*Z4oLh=kPT1zb}iZ;Wd6%`$`o&U&^qe(?Sv2@$mqF-4h"
    "9b5E_12tERWvm=HvDld<zqS-(Q`ESr#afQryssEcZ<j~K<s7rJvbY{hn~LIIbgpahKoBI-ibpf$<P}e5yK6U#7qQ<|Yw>b$JgSNT"
    ";ysvFyxX=_r}&`I6o1dk8dEWRqhchpqn;I?XX)qTim$NB=uvzfwO~uHwl7A6-EyoLyq1-3O9<QGic9SNU-m$Da(YQecI-8-1X(rz"
    "ze`dvg%V4^*gh0gVrIo3$4k1g@8wM;eX%v9WC%+aa|xKRYbKN|WxMSGCF?k-`+Fsu>9DqBEBQ_=`G%d#T1&oT>VB!@6sz;wOHPCJ"
    "v7+RR(3G5o`~-nxR`N6CJOoj~gpyzA$&`{Cw4!gxO?GM>Tk?pOKP-7hpX@LBivsOS{-$mlN)>p2Dc~#B-ck?Sc_53b&ZV*JG3aS&"
    "yp2v@szsviqtY^@N)MD)u#>!hX+3)>m8A%zO5u%{B9JO=gkXC|X;*g1$S>_FT1&x;x~?njE!s-^uxj<AQh-jSpkJ0Et}g9Q*2$$K"
    "kR2@@&C&pC=|o#`DogiHDV@cB@-?Lk!00ap891c26waT=l+sNs>6THtjip)3OToz2l$9Q28nLeQ2%diwS-aA9ky#4rX(?C|rPwr3"
    "ip0UHxY8d<y|ffvRC*Te&_$)_p3?K=n^1az(ws{#;(J~aO{IVVOK&5ITzZfB=)uxQ|9|CcP8xQ!Ot9y>@0KZTFDtVryMbknqO}a>"
    "w+ws3%3yiR+>yyG^TZD*gVR?A8(apRR2IgHueX#Xkow0mB;HP~DC>-r^pP?>yT5!?)&%Cp{jz4H6b_alb2_`GtPiaTEd!%5estMn"
    "b{UjbHVb^fzstauPd!|=8f;phvJEU%uPxid@_8M~zGuhqg=Ht$W$5WLEbRWf%C6Jlq%weLWw%*swJ-af?F;UdJpqYiK-n9*u(!Me"
    "v%$L@IrIMNa->RbE6PJzQWsDj&JN)(%M(~JytEw9LE^3QB6jlsw7e8#)^6oh>=BVvZeh2xlgpdf-hNVfUk(^QxEvhJazst#z(va8"
    "f|UanDIda$AC{M6bLg|ea!@XRY%ib4s(WwC;cS&p0~xY+IlQfML__7+%Thj*JzGC6#||{}>T>KrGf2x<FnzYLd^IRQh2`tXUS9qc"
    "9=buiDMw^ej>x7Qkxltl7RLvd@1tR_%MY`B$DZ<|q+V6t&XVl|%CT*v{1mmWE{7vuj)0{cJ(IV+{AZH7mtVvwFvoIWz2(>OrEk!U"
    "mU84*%5S6XZ#do|m!fibX64Aimm>#Xj_lorapg~0+;S{`f%jDirW@lbq%8BTuD}}Kxv|2YBxMzt4i!!iOos|rTZJ3BjHmz*TmcBU"
    "!XHtOX9eJ^jTK<*jvrN#$~>=s1&E@(A}jRNxu~L&oYq%VA%Ll<7Ht(Z;;)KY(OzK?pH&#en+gQI6+qlvMpj^+#MoC1#fGRw74K8u"
    "y%nQHR>c@J1yWmqK(t~!nj-~WffPmsg3*de(E1fKVN@#GV9hF)F*Wb4ScfnEvSKrk@d|Wh*|3WJz*{ShlJl$zES`$vcm@_w#Yw#W"
    "6uu66vI0F>aT;=l9D7&%jLP#6(0M8@lIfd@OSp0k>bl|<i{YLX0BtJ(+E(0wz~`-i&szbXx8goa*5p@!r9^8gkk45)M&Chb^fG$c"
    "Q?F$15v6wmF003uOFb0ln!$Qc^2yX=9qB<`&<C(<{|r6+SA87I#;52J9O+X<n?6mn>JbL%vw)83fgR{O0WH@fU#f@k*TeYh!8O)b"
    "F~>jF*P>)3NtPZPv-CjA^$nt355=X2;?g$}JL$Wi5-5TmfVm!7O??lMsK?IWn?LA*3hAM_^w3;-AcFb<<nyk6knNr!I2(%EVf5Zn"
    "{TN!gUq1o9&O-f%<lL&CM53#Hig=@+h9_h0>oNEBnEQIr{$9-1FM}6yS&wbZ(QEXZsdbTli)hvZN7uud*29_BBXHMaPf_Ve{b3BC"
    "9{Ac*)?Wa<>V*EfZS3^7$u&xk-qxd+^++e_kwepC4(l<0^$*FpN&iHs^iT0f(0}#MF<g4MxBCCcG__J-<#|_<;7W;Ttwi>)5=r1M"
    "td*|V?)`VA4>^=o`lB+4RT4=hm}5s=D<d%`l}H*@CQ^*15{_+UDt>k)aLM;_Dzj0a0|AUv374P}y<Z8ocO^!k66j53HTf*9#B8pt"
    "W1f1s5~ENF^HGW3uWX|CURS=$V#w^uf#klmay;2NRnBBd#NNu~v`JUF&UP!Dnl)vWd)e-0m&y~Y`1nO7%wOn;N^EV(zEydbwa@2Q"
    "{>75DPpd#}eXXxbw7COSIqd&7s0#Z!b<?VVynA%48qEItdsU4?RzJCF8X#!9szu=Mj;UJCs(4ZLrOgwl`iAZJ*Qz6|_<L3roKZ_)"
    "6;gP|imI>*s$fg1U~a2mOR6r}{DP`0Hou_i1v{KbtOgZj^2KU*_UN>{I*0=&MpsACKZ<JX7OwA5t!2BD;njsq=^Lv{sn_l5D*B^;"
    "HNM<uBdg!FS^nw~>~wW{^+dKBzp4gz=IHm;^O#!tRRbfcMr2xzj9B$26i`yVklFS7YNT3k>#H|#@_-A~+t?#$TJ;{}TdM)`R0HIx"
    "K0t20tG^Si)dy+!#%h2))yKigt*AZ;`(OPtOnvobo7J!W)mD6Hv-;J~*f}}7`Ym|r(`sbwGOM!2oqbZhYy9b4bxjznB@1e>4=nk!"
    "8jOBT3cHlutASe+8eEgj;=kQB`Ao9*no^d$)YMekvY|Bw>@!+WV`a7d%bFGn8d!rcz6MBZ4bZt7Y<{f4xF7$eW*D96Q!@?>qoFku"
    "D9FABD0)bj8ieXK;LDGZ)XZj&+{rcQhMEPqzm1)%&etF%ShIxGr)mIF*B~;lS!Fv}jlvqz_}2g>t65JjK{Xpid(9@?wHX3ntOk2Z"
    "C#|gc&i2N3wohGFbJEu8M|L07QiBn$!RXdpVu!Y+HNQ~k<C<&uve$7daMc=66Kj68RbtWA+#yX>4Rl=1T~J!pHQ;%S?O!Wc?i5n%"
    "!Rp5wYrWZZN?xr7PGNIxHVwa8Tg%?ZAJ(?8_w{YHz-5|RYZ1T39jV3k?484E$Fb{+eYMj-y;Rh~I!<n`UBFSJp4MW}Ymo-61uRjE"
    "-&_mYP%WT|+9mAa7h8)TUkiMq7IQ)3U%Q^YJ@RWeu{`loEjCW+`qh5R9-1w+NB&<v$#&kkwKq9z$p^J}5snAfViWQGbA}FVx8tHg"
    "&R$cS4B!G*v>Bjv4T0ntYY1Y8pO+f|9~hv14WT5PWxy^cLl`PRATvZjVmW-rX+u2zBw(ch@ytc50a%p*kgp*X`^a7!kk2$gOB=MT"
    "nDmb!k0~M2P{2~VB0~u~ICe19P~XoCb?oS-H8e4;8*V_V%z*5rp(p#+Pcii32wraJhey5#x>KN`Kg%BNGYlr_2*VJ%u*(4TYXCfJ"
    "K>o}yid?=h0RJ(JfsAGL9%ukP%K!+-@F5;B2_t5hjFTyl8SEHZZkUNT78+(@6DeSO1DGj>PdG(2((oz3vrNNMQr<Cq27=Un!wPb7"
    "Ghmh(R-qjxnPClOZ#H0(8P;Pr$SwmCbI$?{z(NdA-3H(whFx&%J}>~lH|%3YX|v%FD`FfCfFIWxj<Z{@8wMC!17K8BwBZstyfs`E"
    "?FM8*4TvoaaO4bkz!kV_ctT$sHeeG_H(~e}t&D=DkCKcCEsb!3jS}H+1nIZmT%#KPywRPN?+-S5vogTl7|8OD2aMQ~xFE<F!HyFT"
    "7-Pw4krB4j2w>5OY_kz~q7m4HF%1jHh}h1Egr*UkKO?d!#vEH^9#)bOmeq)?iV?`Xv4pbPjb$hxu{LOd5t`jt4FNA-6dRj3R~u+-"
    ";U1++jIg9eKpbP|8GEu{(tE}}wwJ$4e(xLmk^G7g4x|yuf8!vgj(-^k;|y6f<50?~G7jg+FPe-%@{Gu*88MQ^aq!@b!0?O{ZQHAj"
    "ABuG2bXyhBb>qk6_Ky*pqK$y@jDUTXh8i)7M$oDgCL2G6KV}36&4^WE{LFR&^v;NY;?gc7;$<UP%f<~DSmP#=TZ~(fsv+ZU+U{h8"
    "`ZPjw8V{0vk`a*j;jfK9U?7Z0t=?%hf~aGJN-*BQd@@2O81K-<OUB=!MvY)6Ep9e~nD^g7<7@ccM(p<0O*aYAW+KsQ!kC$W?V02_"
    "2V2LaV$tuC$sQ#KdiKBsAJXK`vh^V*A6ti-g4ix}yD5aSN1H;iq0h~PEy0#frf7U+6Ob`e0%^{fH0(TUtSK44&IE_Z1WK+685Wb)"
    "R-watkRCI^I-3xzoAPL1e-p;j1SW?G<7ooH%v3~mjV46vCfICKDX4xX46q59iK&8J&n!3T>7~61W{L-xx&e1Lbr<tZKw?c$;ildY"
    "AQTlc6M`3QoN2VJ!5F+1Ua1LQsR`t?iovFd!rcUGD_?J#&0^vl6a4;lgG}&%0=Jmf*?tXhRMS^n8amd5opL6)rW;0^cC!4{Bon+K"
    "6W~M>P`jW&(<!2%rXNJR=|{ZdG~^8AXPhJCHNnX@T>+N%$n+a13UwVoC#eHBs!k@_>QwCVz@-ilY8@cdI`nv*3ybXc>ReGm6juj_"
    "z0Ma~*Xn|iGpmb&+gyiEtAq2H-M`Mta`zAGpqJ`EYZ>%ST~CtEt;0{R!<NE2>~*b!XIO`9aNTgCm35f9b))dgF}N@mM|49SW^dg@"
    "&==}p)9Mfr)nW5|9el#Nj{y_M)FIL>9#jXGWF2N|-DlWHXJ5C4{U$}$?MD9l<GKUbr{28|GqMiIL>=~B)*WWMSbZIQ_BsG%x83S4"
    "BGJ904!elrzo~=vsQcaa6~Qg8gHKoopRf*bP2EGBW8-Dr3!(vaKsf7Olh@%oK$~@dHS0UD)40#;;lfBf>w&e^qoeBGftuC(alp{E"
    "^#Sa1sI0ytD5me!M}u5ZAJ4pbOFg(k^(mlP)MMh+W8&3oZ6{f5r`cbRDOZn~R*&7<>$lYd2dc-csz*}xj9tA!tgknUwtD!4_3#Gk"
    "EjVvxMM3v^#5-rQ>!CpE;fmLzo9hv3)(<7orG6}tUp>08elqqfeO^Buj(<Ho>U#V$Lj8PpC`+w}n^eD?<yBwRV>937W%cVsRy{T;"
    ")Z@QPURmq6ViDILV8zxR^+#A~*i+vQeO3>+pdKDx_{e(9sQNSb!tep=;o;R^r1ER^S6O-UX#FjAn*DwKT~=PpsDDJcR1eTKY;^q_"
    "ri0V!K?X8+fWkCOMV1+upBV{Mv%*$^PBhy?i<%u!aG@o=&G?Ig>5gXL1ZIERA~#2{|9~^*D0W-E%8W#}84KGCa*#QJ=Kf}e8$0q>"
    "a|#C2oJv1jHN%*i(@E86&ZL%5vkptgjD*34wdNwxYA(jbGL}v9G(#_&t5IX*r1!6w>&R!N89<HMidTD^0n?aaU(H>R!2Z;Xel~X}"
    "$!Ih3-ez>RxsUAx;f@(P+T5Qd&o-N}Gr9ja=8-JzeAEo3Y(|J_Mu=&~L^e+ok!G;uVsg!}j^@wtQdmdx8WyHxGd44s(fMYqY4g{R"
    "9ky-NW|&0tceo2v*?d%}%<X7}zj`nu&@`VGY{p*!#0)fJL7TCl&46aiml0bYF(b`whBszLX4{OMiun)Rhgoe#v}4B1HiI;0ej&P="
    "k(o0Cx;MW;lDGldwgFk~1`J9ACUpZ=euFcM#_<hMwhdVQ4cN)u0QO@8@+1w&WjDaTX@GCjfHXt{$OjD=lLlDLh6KbOhZ>UU?9K)_"
    "Hw`eH4QV2>Asu<vhEA0KWdj1whEm*AMr{ENnCK09l7G{H0I0#ryl;C$Gx3rJuxA^(LZCn!fRZ)92W}V!ZPhT58jdx5gl+2$GjRE1"
    "(bfQ~)&Q&40OEK9Y+3{IQw>YOt6J8u3hJo=3ejq6_z4a~P{VbSg*V(qDBti1H)1bH!xIShf;3?BM+4H84d|2xbc)4}8s1u*@EQx!"
    "M;1^-Ezo=x%ti|~3Rr?U{@sI?5L^j`09Us}A!TW@Af<0XX2X&QNc@Qf6hRAo2McnM7EDM>26>*aWa0$aumxJvf^~1f-o55v3rNhC"
    "LOQq6Qe)$2Sq!$8MzpABUb(@7&DuA+Tbf7~Yr#fs3zoa3yX^#>W5I@BRToPyR3mF|=_gVwn2#3l@GV0`y9GOQEbrqQSooH)&;k}r"
    "NeiZ=Ws>a#^U{J8yk$BER(o6Kl1r^+0T!bL|Epku>ugzWv*?y}9B-Xy`I^4CY}szRx|1{$EHE_|!2Igr7Hmfmb1aDezAdqwVTIqv"
    "mh*^8G?ojtw!h#>n2(lgwiAQ~mYZ1P7R*e`9otg?d04Qa!-A=4!6vhs<(B8RwQhNhWYj9lTQ0ve(gK}fCEN10Vvbs6z@Mzp8de3l"
    "|7%s!c(qjx3vLCxWCbi@#cZ|O;3X@Jl@-Hf^`S4XSpA^@tk^PZ4WUV&Suty^@V%{|K1DpVf*@$c-dHQhPir<>jl$K6VB3oL%Zl!`"
    "f+1nW+_R#CtyuL|STZXJ5mt1v73$Uswo{80ewlR`@qFuWDmPh2k#wXL9c~>XO0APcyLF04v7)Q3=xQq_s};#)>s)cfIuFPBqTUK!"
    "Y{mb<^fX!5P@=(#EizV6_N{P^t-C1efEAQA>j4N9fwdhu5i8ca6@ZczYu*Z^&Wawk-oOK<Snq=nXMJKL#5FPnWHu^=rV-1z5eB^x"
    "Dz?!P0!CjW7H=bhlSXt!Bcg8F--x-`SU?*NHkM*$G#YLExyEK2f3C5W70aJD!f$E(y>SE_y~Yoq`5N(q8mHMjnnoCwMr`58Dr!Wy"
    "U1@1tVRK*_zpyzljhk%_Oyf421Jn2&{?6@fBbMXT-i<%vj}$sJo+b6Y#&hg>e|+OTR?f(1M4Z+2WD`uQ>PC|<hh{W3MRCyB+f9XR"
    "r{C68N`n)d>M4CkQwz%$SekmX{OiJ|@$4p9)`b6IIQLG|e3r)SYg$3_{HAsE>!zl!XyUOZ+m?syrbF~1u;~X7=9(_D;@HimTda7|"
    "r3ozR%PCE7@rP^8D*Ub6wq`$8pZlsghFv_bH^Zo`G&L8ovdi3N{87|<SDNt`Dx?2y?#7bi<;?>@qk5-#6n3S{n<v=PZ_U`gwnEvw"
    "+y+H8L$TMqY~BO~)cg%y3vUK>t?_yDSvonq`7%xJ)%?4Swbu+ZK|iPYId<qDZ^l1wJy_Zzqfa}wDCkvfi<2!K*5XAoXSVp!#&azl"
    "$zpCnAlVWLyViolZ%edjYk?JPNh95ZmMp-|XIhX{?0&07&yK4LTg=$i8r;&A?aK5m-C5dYLQ5}@(Kfe$+s3IaLs{*2u>};ZyqPWI"
    ";n1~Ar?c@bvq3@}+%lgWm$WPZ-=YP7wKBT}Y?~IaZCXBsAgXRzj3c6j77)E#K4;3$Zdr#vvTH#gmmJ)J|5vHH*|LZ1|HsjF2Q+zp"
    "U2`AyMg+x;d+)uqb&tAdD?15<gs^1qmB9!kAprs;5Ox?^N8NQ*oUN;_s@1x+TI>8-$9LZE4=@|^zR!D~d(S=R+;4rcZha5pb%*eJ"
    "FlnNVzR1jcv5I|BDlE_RJwsNLeZea6MUv_Zz{nS*8DFFmzL&|W+!q_0FW^&OEOuWkcHbM+(B1bBym5>#g2bA9U*My;tNk3Am4B(9"
    "Cv!a->4)V1-hDsNxBXZ7!3l#_`ptwO+;1uK&^+>6%RJ=vetc$Y)8HqfsONr>V7_<w!R>A6O}}(#*9?9dXx-lW8MsD)pP5R3@oS`?"
    "QvJ4b@Rc7N6eCCYL4_E<&kz18y%m0Epp*8y!FaDr{2nmdo^gIp8Bh1GAB<xXHu`-<6Yd{>XXa|k_jh5V8*ThO(P-K257DmaqJLjz"
    "Q|;kDgt;8>^@k~0*iip5%y!A2{*bwBKI1=?>;wE!XZoYg^q)a}X8WVi^q)hj$No#1?WG<5E77)}<PU_ff1&>m%+5XEKM-fr)nCLq"
    "U%cawD^*hIAH!@{&GARu=xCHb&T?d^e-3>g<u7OUX&?Oa=x~}p1eyNWGySn=`j?<pZtGtOLAXDZ-(UXnuP3J@f8-?os5tza;U0Oy"
    "-$J`B{@aNS_6PFn4+gXU9<tr)zmHs)|If7N5C1c?u)+TlqoM)+*KiP8{h>q|7vT>{`;A}x-=U0n7SIXqUD^N#=IB!p(1ke-yBW|6"
    "4Xb?t{cw%;4*>K(;GX~-3bS{>RJipC17^YD=}N%2jF<UWz!GM+vwOgIjQ43%z*>r26#%<HpFaa2ygqOwAQaYp?*dRJ5A_a!9_8l|"
    "0g241BRC+Nx!3g!P%_8o4+HX<%`&e5HMHn20w6fO*Af7%D4>*bI|pF53xHDL8@m8xX938}0_vF6p<@9SDsc`#S{AT_jv4~MCyss`"
    "u!k2EfNCoM-0gA41JG$a)hXZ@`Y8b?i8n9+XhpzT?#4Nk-T}zf0xpwcbig(0JR$&bI^ZtjZ66tczSG_0fT!f%5%8QjKb{%zmQL#f"
    "{zq0N0Uz=4pYQ_~MZi~HP@pXWS)c<_pTMr%FSzQ22BP<<>>t<{&msp21fwu;2wD|^V-Rivfh`#-0;d7c$PAo`4-AANArQ4}AR5ns"
    "$TI@x6MP0y#|AFK58D2LOQB^6L>e53Eike$5QvF*Z6Iomz#mZ61O@~8@eUMle-;P%x+M?|%D^xbHh~eSU;<-luvK6Z@rna8@CisQ"
    "0<*X~*y{pOZ3GsA1Re-LGEhr?{{@zCPnDwk5Lipmra&mKJ~{>N;B^H4$kPWRr3gICoNng^9%Wq*Z4Nv`6V?U(N;X>q(Uc6lgil9E"
    "2)x1lpZ=oX_XYmV?0E@+?`hwcz>j2I5(xT9AQYg1NEiZ9rv+ItT3Hr^q&5giZICUGf?&;e-Xo|pIgSVde2`rj1h2}VevCT2g2v*s"
    "<OfYfxClbHIQ%Z?2j<!q5QN4?*{2{0&6pGf7$yj5RS?7gLGb>O{2l~mYhh)Oj5+qb9i)OMSWJ)}K_ke(#fzX?#?G$@YGn>HUkB}C"
    "Y~Q<}eQ=)(0>apDSI}?JVgDP1zT52aK{vRl5d>(21^vwhji67=j#q<Kjc^f+rb95kK`_2Sur1xZ7K~kCa?ju{%syKZ+>KFHN^mcL"
    "D!~Jo!<fmzNJN9NqX!QG$Q2B#T<{pgjNpmPUStlQ&8%wOgXaTkiVj}N+-J-T-oV_hT?zJOw*4;$2QwF?Pq2X5{>_3#*iM2`sRtv+"
    "366w(;LqSV<|Wx0oIsAh1*1w222dCb|H(K(u!1(d3@&E&gBAvBxo5$Vt8)p)WfcqvHrT*{(!sE26txC}85ImvDY%y0#{`3x8Qe@a"
    "I)Zm0RSW(ZJ8ye1gn@gP2O}}KusRs%MCs(<dkC{h!Ou9>bnqMI8Dt3l#JuZzz)r;ZN)+FL*@nO6JMn_}s8#qV8~Lux-sUX7D|3I`"
    "gWsDu?mx#L#MoOeJ{&A<ocN&LJPF~$4R&)o9~n6x899GC+)?}S=P{?#8b0><17rD6WGDQ@-^y&_68U~?m{$^?kMBO2AIfYzefeR`"
    "bND1ajtyUe7|jm{tHsQRkK6yc@qw-K<CsH?8y}S)KbbCd;se{^!vrK~6CVfbosbVWm9J#>^MB&!Q@3UO0%kW>!iRc6)Ss_Lu;2s1"
    "=Ih8VlMmk{pC&$zARpaG>lVJ5?0xwNO8iEsmxl7ez&Nm#-;UtH|B<;3PUG*RO=W!W$oL1ysvG}je7TcYS~vNpux|NRKnh9WU*n#^"
    "QoGv0NB(h`kF=403*|W<APD~f)(ig;bJ_SK9}<Jw;e2F}gTC^iu;RbQ)9-M~_#k`n0fq2C;f?@3-c6?kL@jRxfaY$_5P$%kA%GG="
    "wnYG%$^BvhTul4z5qOb(hoCE{Ac+ER#6$t`askqCK_Bi8&~gFLazTH5cL9=70hX>{Fn0&#qyXilU^vkp0cw1~NE%ctKqV=dOslU7"
    "rV#5b0E8j{Y$pH?D?siln9Y48pgI9UoM16MN){}mJ~9EqngH3o0DVot8tQ*W0DAjE0fL)gBdxU&pxPJsQsFZ}5YEsn0kVBT7;Uo="
    ";6fKfasQPV#@kXRNQAssB}k!B?*#zL1!({oUkfsL9|f6U_zALb1GY&58P7$49;N_zs{lPr0TN?D0dI%^`Mv-ftpItx0OwfH1dh7E"
    "!u{GqHai7SrU;NG3DA!c944<#0!ShSkV6X4iV~cJ7(;LtSexK7KIIA?MO#^byh!i|2e}CzP}mFss(b-DEQ05>s;l4?FHe9zrT}HW"
    "07P~HTA70Xk<B3i@GAi}6(OKLA>xV95&xnl5PFhrl&}}|au)U>+gc%Ndm#dea4<gKB*f7dqN*2yt0zQvLI|;y5TtY=4!dv`G-E;>"
    "av=Z};UcOG6D|k$TDXSUuaF2~GA3NdtY>8kag2qiMk1v`I9AmN1Grxt`&<~t^A|?&T!e_G^1(thCWOhnAwpa=!c+*hgz4nsAjF0u"
    "1pX&fGON8QLL60LK31|2Ig3z>U@I)c5*M1eUya=37OYMo_G@7qtt%IzjU@z@GV-Ai`?V01CC@Ly1C%&Lc$j-F4zKV8ccX)Q6Cgt2"
    "SvnXc1dUsW9`c`Cgh021SFlQi=>K(%6yBo2+l9B8ZTd<fdJjTeIKsPBoGyGo+Rs9q0wJ)({ldop+J(<)?|321rG)RWhJ^6pnDR~t"
    "RmbwzA)eUa_J(u^n)xgQ>FVlUA%n>#J_PA}2v&T^2<{Gu%^{;`V0H-blMpBYLZ&m<(b*w5<RNGohs@(%1DZ_bh!D6tFLMfkn`(e>"
    "2#{yT&LM%I)`x_Wb4f@P@0XBhUP;I{o@WT4)(|9t9|J;AEe+TZf}J@8m1qcHlMn+mym=utbkQedCv&*&5OM@>M3No?_%s9^m;v&T"
    "OUyCzUC31$|2gC~@fL*K<qZ!(4Ict!>b%b(&q%v3<R9*FgpJ-AA%IgtzOX*}V<BIO?F<Eh0h-2fp*Fn2P+MM5DDeDHcU+&L9@OiX"
    "&@Q}^P*41L;Th-vL%UNy`%n-XLVMym4edkc?}P$y3dN!f1u2(b8ww|fchb=DxJW~>9z(GnL#N^(hk_iq<!mSt<<PmzedX0qbYep1"
    "(*Vy<z)hixnDcitLs!$=($HXvOAZYoJAP;=Qkqc69JYpr@j61$ISa*x7mA`j6u$9meh<xMR*$EK0!b<k3N?}4y-+wl4+@1uMHOns"
    "8*1^t#y%E`BstUqg;D51WURwNK_whCCbWY#oeVw8YY#m~8+(TWh!6c0pMQ}T5Q_RH6#TQ$TVR-m-XSk>=%1hrhTi3M3x%LE^e_Bi"
    "ErmX3HVLakVYyR0O9a2d$)`nbRK8i%6TXH=Mg1xEchM+bkO&<r(HQ(Yjz)A9VM7xk?fWH2w3OM*8z@=@uuHTW&%$+Aw2o31h}Po<"
    "B&ec|_}PS4!v^(~vj|p9ylEm(3a*L(WQbz%BzQ@C4~t}A#)$H%|9TO0=_-+m_fe$AlgQ>o2xTIKGLepaK8T>;x$7b_;KNZ7ih$0G"
    "fX<7I)Y~jF@j67+IK(0xwh9prn+P0CQ5{|i%u@trxCn<&1k%FjV$pu8&lMemoIvyo_f{w^L{M6Y;BYHCOVd`0&Y?6GT?J!Q1l&Ue"
    "L67JTv+HdT{Ym{CM3C}`z*7=EB)eqMV|+d^ebH0=3usC7f_o5vz6fZa=wGM;MA+6uA82!Im^C=f0b#bFt!ctKgT;F-tT(giX$~6*"
    "f?Gk@P#TvN25a1!6JfJxaededI`J@U3mu#r1{<Ic`@_Ovv%E1Zg??}eOQp`nFtjhivUx#aXr6{)w+}-(-TWlX0EXtsFfdr$mxncz"
    "*H2*<UPl-_8^WMw3Pa013~?%K2Yg`T!T_mte;#&>CZ&eqyN8`4Uz;$veMJ8kb`@!T&#*_dc2yX>q1GgYz2!xOy~CS7(A?-SK$c-2"
    "$-OiTK|T!0uNYUI7>ZlxZ^W+De~Z|I0t&?4s9UzU7n;q{;yxs>6(h=vhcK#c7Y`+$Ix*spcqF9H6U3v)`>q)4N(^?k7>x@tXbfTm"
    "Bk@F<_dz^~LcWM6;~89gVr;`=><8l6@Rt!Ug!+Az7?kGC8u1#WUbDpOp*J5T-inH}T<k}lMsWZ>6}zk$u;uB0#b6AHfvAZ^<XIyQ"
    "!y*%lc^}16d^R*jVld{!Sdrpr>Jlr)vJ^vFBt|F`Bf}D-V<g62EKb8?=_CphXOm!%7zbXA122}7N3s|u#YcvVm3RU64Ka3Ov5sB|"
    "#FaGqnYflY{Bm9lOM<InG0M7}<KhF9H&_fUj2K!NF$|Z*5bdQu6Q6@3_kUtg$>-e_V?z*MVm5<C;_GN?JQc%xNc3F%n089V&*<EC"
    "@mpr?;4Oytz%ae|D;%g^N;*O6GFpNRUSh}Wr*4!$?lWYE1a-)}H4?DlBmmYWp7^&Ls^f<eZ|Zhaf*eVLkSFn>Zm|-Sb`oH95~N0w"
    "Ar!bwg49TYJy|lEo?9g2soQ)BGTNjM67Y`SNT%{WN~Uu+W)N?S1hG(p%t!)Rv}7)R=J7ft*sUcXA4?DvCD^qkXk|*!Z<3&sDFGBO"
    "0T?PlQ$&JhwPY3EgI!#*p8CI(Kq4&x?kou;8X^HODuKR4g3hJ{?GOooQ3;Y_3G^oPuLK2>1oAKmPMsu%x|t=h_`^7L5@<gqICT;*"
    "4<x`xCCS{ADOA)&g6l>CWLlC%Zbv039VJMiB>CJO7-2|Y*XL-Kps0{QYbil&k$}k|G0}{Pl4=^tm!PbWAUl@SGj=ghvY)2@Dme^;"
    "o&*V~PaY=89SV++{7KFN$vy1$5_m&NKm?P#M9XHI1lXI~P{}*SviC@k97(>?q#ofsTz28WZocsg@50!l1>s#O>~%O2BHpd=AvD)5"
    "96NM4GNN#x`{5Am6|D)!UKBo+yWYa#2GVCz_!9i7@TIgVFdSN)a2(R`wJ=~C5xxl*UicPfcjJ0EdQ0I*J8vHf7gG26;V7%a!<f7H"
    "d^onD@M!vXSvb74!jTq*r!ZShTX-h3>f9c#q?e81Mc9x#!V!qWOTc#B7OrR3wu{11FoZ)97mf%VZeoru--XxG5L5V0GGvGEqmrlL"
    "Cz$p4gW(rx(e`j~vd+8+ze~O5gx{lovcexS`>(yjUsBu9@K@BODjYk{TUj{r$Z+J3;lQ-a{!$*?PL)y{<}mlT6c##Hmq<NOVp~gr"
    "Z0$WDMJ+AG#x3p5oDKQXKFrRlN;(*j;7#dp;@3$>v94>=q@&3vS~`w7@xGVh*hwcdm(|JADYS8dbUN#GTp*oIk^xd|-BKu?q)?_x"
    "u}Gz87D>?z4I3jxlSsOX@$|n)SJUt}(siu!+yd!(vN|M1MlXf1U-~_M(14cW;7a|-YO@p+MJd*+6l+zAbt*;2P8v?$&Qb^$2TD=3"
    "Nuef}Vp&QP$-0LWF1AvH6=@oqHT;Pbp+qX9&Xc7`L8XOsQzliBL$MScCMhc2n@6Nrlu~SZQea2VJf*;nq&3vvURp;}J*187n;SwY"
    "vU+I;Oe?>YqIV~~$Qv!a3)l5}Df-P)>`l_wSlr)A-;m8hDT2846L;eav*98jZ(Iag9ud~Off3F$A~B*jrNl*`1sBmDpKv{56kZyE"
    "3?Kr1rik%GUm_;(IwH_sjzG>BfuI~QoqG^rAOc|^0`O170_u_#u>_K*h~?Z<t7yrqh}C5MG~#>i7xbYKI7|^C%;{k72q}(F1Xx26"
    "v1D^A0?RN0p*JFlIUOAz0k%m*7Jjm+vvq`$+1&Mr$isn&P;<YqEF+K~M1YJHQBFheMBs{zFyXL7R6`~aQOmm9m?G+t%|!e}W6B~h"
    "CT4w1#8tS_xkNli0v-XMw&Dov)DhUrB0lp*M}kZ2yDJjioycyqYh)x`R}w{$s2T$z2k<%~2l3J)QK3XmgoY{-)&djyMxu}Yeo*8}"
    ">T4B=u>&I_*B}FlT+97h$K6F56p8f`i8Lq@X;35zlt@rqBe8BGaY5#EkA(a9<ZF@J;Bj3anL>TfN5cCgG6Ml8QpJgGBK2hTB@)i#"
    "ktU?}4v`I1tB>4)m%wEy5{jS{iri0jOCt~9p+mfnk)X*$qS}Z&Llg5NA?Ua66bX`b<ZW7hIr1KL?;80RUWi^;<lhj*M1G(N4<ZqZ"
    "qB>F2b7-Dua!gbgMj`);f&=-~f+$!Ir5=kK%WTa4QD7C$kVQ>FRuDChylkVs#rKPv&+CX<z$=LY#utSEAB6xPg#aIg03Wpq?p8lV"
    "p|Nv^9~DII1EYeuckp>1qXhUtFpmnsyFy8@F$w`G3Rg=M3`93XAtpt|z^Cims1$O)6s2UI8P!p6db%?r3dWYzK2av*3{f@stBA%?"
    "n1m9A#4f4{>mds4p(u2Ke(V=@kOJ+aj#G0|)EVrY=c0fTPrMm*14bIPQ8*w`xA6lnRR4;o7w~?Idc&-WZ$&{&8ig1X1@IvXS4h+s"
    "Mn69U70_<;_-Mdm(b!z0(GZMAT@ekwIj=a{lO_*|?#p=HtD=W9+Au8|kZ74XdM5dAj|Q*qqhB;4Of+=0|As}cXKr3?(Qu3sZHUH}"
    "7R`s%=-_DNCDAw*(IVD;*4pSO=A``+oybNG{4P3)S}>&uPvv1th*r^%nb9UpUl|eI%xHu-dMD|6M(@Ry6MYmMtliP4aj>Fs;YWiz"
    "5&b(gevH1$SjmOx2e46%ihj)N6%Ecw^xrsk(db4;zrr1$F43slqu=4!MStavTZ|KqTZ|iRj*fw#A_gta7<4ydx>KS&rZ25;iy6eM"
    "TiRogzs11Vp(H8>Nm&f8{}}WSVrI~m{V{Xcc!7J&LT2}8dJG7sS2|+8WA0hEV}OjrtijI)x@{HXM<P`WN`n6DV({H#5G-RN*tq@5"
    "m~D*BvyMq+R^Qx>LAn)#-8u$!c}xzo3K7K=Fxx+xV>GO<)2$dSx^UZLsxfpRA*Pm&o{j-~ECvf9W(S*{e?Mj)9ljj{oGRu38?Lw%"
    "1EqD$b><k~KjsfM&@?CJPi8kHECww(W*hSXj@^S}KCzM4o^5kxV;fwyxiIhCQ`>ylq<epDgJYq7#J2g2*X+D)<^SLI1(o#8wn*mD"
    "Q?YFu8+T*UHgK0ae&2?EM^*7QJ?m2My{&;+Yj<n|t!3n=ZJ@Qhir)4sY~`J{-C_=PL$>|PTpU15VqUphVxdr;(l-`9yCb7wXEC4e"
    "ddAMiK#iQ(In1*$KGq-HDZAJhHZsmPHUThi|5*4wIBbe-z;SvN`y;bj`6%`{b4p2$J;8cMABn|Gn#%jJmsyVlZS0?vawql~HHOE&"
    "B~yFsCpeM5h=bgue@Pr%U6)LX^8tq=B5o|;vp#W?nR|#$+#*_276%?-|A%pFnT_AzxFF_EpW@)7d!{Tdnsr&66qm|u`=-U^llEL("
    "F{3W3xKh|C#>SbM^DgVS7MdO!w};uhIT3dN%gH_t;NU+i;$W)Wy&>)jB}K&j1(Y!%?jigy2E@U~$G3kR*4@u@<KdRa-xd#cT~)7m"
    "6hs~Q@u<FIuf~sKR`bTj&tUdGZt?S&>y@PVWtf<9JANJOKDar4Bdr`6AAtU6QM`n?y>^O^z}&K$conlf@JoCV8(RNgJbYa3Z^h$y"
    "MQw`5@`&HTMpfCy?}g^8Yy43vERR1%_sZihqn$i19u1Sr`{Lo>@AJR-{~$JLO0Z$w)v5${2yUk&^rDHu2}9_bRl*cz{d;x7T<-oR"
    "=JMl&giz+vb5cSa>$TuQ0!jfVmjnn3Y%e7MpEvxKP{W))A4xE?-okYWJ18k3;YY?2e@xiN`kd*UaDdsg{gH5(c3CH!#$m2WxCV$i"
    "B>~!vBuT;xxH_##z&xEt-4ebsXIGm<9_yLAIMEqa9f64ep|@X5g!%loD~ZstSAR)FKk|wy5hh6Y79=iYwo^ojutRp;o4A#^&F!5C"
    "3$+)|5~DF~<w0T+8#E*{(ZpPMm5FuC#aW;DGjrT?C$WQh2G%5AVs1+&Cf;Ih&dU?;faMpF_>e+YCc>gua3&G$wHx~qzcBXY7)+F3"
    "S(02BkgFv0*sgC(g4^S|_$1`7U7jYP#dvE+5(J<|rzFseGn12Gh2O7B5;FfJ2oaKyswS;vF7NG<wlE*j;iT`Gdro4KKly)5LMoMn"
    "R4OTyepDri$opbaEQQx5!Q;WwJt>v0Iwrx8>VLeXCSFidGqasBJPH2M9WRr1gVr-NX)pEoC+PrbwkDl~CEBE<^R(VC3A)uUq9lBq"
    "Z;mIyad=*P(%-1*_b0t#_D?n>L8x$ke9}ki6`tIQ7lb){<B~yayPj-KN#~Lg^OF(tlie7*e=OOHdL$-y<$X+susa!PXfjk8$$*-Z"
    "kuN2qoJt<X9C}12Phj@3^OGl2_aBoH9Fvh3B}0jkJco6ydY=p{v|nqJ(N=Xjmb{g@p3g}ZfJK~{EM&IBJdz`sOZvs+Sm@QhOU{HP"
    "+waK=X65XZj3GG7?j;+ThxFUzYUVWPZE`#7X0tJwGau3?19(hEF|s2g`8c!QI3W29bSy#15WNo&Cxb9&r%i@mz#YHje`(I=6f5TX"
    "WqgV=b2@x3#htmb%PHNMwe<UxzRZ5h!4%jq?siRqx%O~v3QE8f&=VF6Oo33!ZB5E_x;8rnRHEynQs7+q-Q$!MFvm5ftiys&PXVoJ"
    "VPpzAO7E7ZK*uXdPeIL{g6%y8E`;hnDbVVq0QO1&F<^m1N*wwy!jyQjyODxEPYSZ02Ps*YA2%rlgu)aVc^^wr;0-9LQ}XdIpu`l;"
    "fhjGejDGr@Vj%CL6bMB<4y0f@$*v12b!0a%1t~y^g}c#8{mN4yP)h;ilh7jt@hBrQ1?$1|ECtTu$ptA;6trJR0m89<LCPDN_&nt!"
    "vl%H&fr+ux>r`8273H1k!R+RKOzp~?Y#*ogM!P06738bh-KoQw^(12|2Jkt&O`S-`7pBgGk^J%01wd-nr+&w*$9Sb~WX{$tslXOe"
    "Bbi-7TWTEZK6`U&5_5R-AQd@nDsZnKoKth5Z5@@G&pMynovI@CFco5oRG?j{2KrEwT1~@lr=pvcYDUqRnrflcv{WF@soUv9W$G?K"
    "k*Of=q#mI1i>XI>M^b^JrUJ@Ig+#pD{nX2h1}{jx%KIS|7*^^{X1hk1`k2-_rE)`6Qa>}&EJ-7Jy(SGF&65|WfqR?qD6J23>{FZu"
    "ho@do(#F!*AJZn$(F<v?xpz%lj2Jv3Z7mk=i?q#{qx3q>kGbU>NP|zQ_nkB`&HXnm5thxGv?Owyod$A$8ct$b4tEE5NLn#{>y?Il"
    "Jq`JKS}Au2^<x?enzTxCb4~*_)cZqP8}}!7kaK3*kGzj*pzf!k_n(F?cp5skY1q!wK=eq%W}bEoTdOSXEDVjFrClS(;c3_LA|!Tc"
    "0PE83(6^Q}faYmnf~NthOM8a3eJJe>vkqID_KDfftVqM$t?B2|u^Z0zPxqjC1JYs9>eeY8mvK4(;B??s>FDScl&2&4J-sA-JUN_9"
    "pUhl?e@I8RlfI1go0yvplZI*O>CtRn*T?BfE?%b>VY`b+$BewZ{pl6VRr4_&+t2Babj&XLoRofuIsP><9haykKK)nFj7F#5#thGZ"
    "^uL+&mj9)Lyc%bl0V^i?;0!P3e&0I-a|O>%&48QYlm9X%FlV3188Eu{AC`fx@c_RJoQW5wGvF>a-8BOj+?ccsF^)-X2FAB-y`K@s"
    "oYqS+5Ip2}GI9Vm#$*8J$biDan2~|ddGBsUDV=|rfql`sB%=+gP-DhEW;=O%2Hb6Ttjze8b)VcR;}YxD^fcoR>mC0k;{jvimS#L-"
    "cD?Rryu?@Anem=cNpl7)_+IYF<T01Oo@Cl0T4w@rY9Ema+mV~!XL<wi%k0M-XE$U*w>(jwIU2?5xXiIM!<ab%%ERTEGnm~fY34k7"
    "ygBn*MD5H)q%6*aL}_7B<_4PCmI?Y*kN%kw=I}t48O>Y+{WFu8$8mjTGIigSiJ*~*>@XAcVP-a>L1qq#=Vqdk&O{NNi7%X~rrzIW"
    "Vvf;FWhQ2a<z%)nJN1RkowU)Cxrec)icCn4f>oKvm`6feCh)h1Gc)1H`h0XIY$5+#n2G5)zrD_U#AZcx%>+!IGB)#HHh9eD%y-OV"
    "WMLKryzi!E*)r!2QI<P%`K>C;o6UR}k<}BG+OVwttjnUQStD34g+~@j=PaDT^|o1)nIlcfn!&7%1GBzic9&*nEn{{sbF<bkZ%tAb"
    "=65~$m=(zEy0m0L7H164f(rfT;H)gxWl~(0g4ummW)(8G&Wo~&Sy#)*EY!VOzy-2OF(2c87W}(Uf0qT(Zo>YodS+EPCaak_7d*_`"
    "!R(F*vyhezT${C@bs0W63sm*Dx3W$$r%A#rbfdDM)6IgnP}Vuj?{mmH&jzhIpLK~jg>J|~{~+rM&7iF7^foLDkt7T4+${L{8gsHx"
    "LuEan=6+d^nQQj3EErK-nwAAeK;Nu4toy5&tam^pM`nE{{`M>oC9=MPV5)@zb6mC!vvw)X1}K>g-f!*fY?K+<U6|`~V|GvGqDaX0"
    "q3+*h_h-XbZ^#BBnGIHZpWtk6B<-ARD7V)~W-nsa-%rb4hAm}f_6FwIDIt3kcJblae$3r<MmCrfdv)1h7&JR)hvJW5`^k>Py2_4)"
    "h56TPSd4}a$cB3?Z%4L*IW)RvV}r>qVx5DgXRBFX^{Q+wQsU5T9N27_&SaNkuTo?ifP-zzHZtc=zhnb^$*yI#9|vYP;izQ8PS5yL"
    "Hny5<@F}zR(1!cj2bfF9wQQ)25`WG<f(MV%KzTM?kFrmaI4T=KI{P=emYoghd-gSYGCKPf_c?#!bGBzc$Fk4<hkE#AW8_t0VooQl"
    "=^QJVXb;JOlkCFBIj#`pMdSbpYo49c4VOU<Xu>&wa&r*8a{Ayh$mxeak^?+92S+bwDEIym%(^r`2Sl}@zByAcWHK&i26OsuY|b3i"
    "3znP(*eY`tbMIWjXy5Rh<=8)S(8kU|!Ira@y8{d(2jbA2E!-<XTFn7tJ;$H=oy!4In-fS4UvdDo=K#{lfvere+#D(QE>MDV0DI+t"
    "8s_ydCx_mh&QZ{?f*kY%bI=dWK@Hbmn^VTv*jYIy<|GWusYmpgn*)OwK~4^4fy|tja~PGBKIa5;*)}-mGBu~?ppw6wpM$xkk7wn)"
    "W?d&H=e);MvemgZ=*;G#>z9j6Ef-|eTpTBtO}Sl|`!vFQAnG<D7n}E(54lj*H-zL)VvdI!a%a=l>$x}xOE=|yOSNlrS0nlEmiq%{"
    "xh%=W_`0T}xng=8mKzKI>Mpskso0g03!Ovt*<1z46=}Hz_;dI&x%e`<i2ZYq<l@WhyOCST*zQ%iptp@$p4&usdAZP{ZS={7WIh+m"
    "BzGtEiOBtlIe2&E;_Ib+&OOE0tN-PqOv*i)dx2T4DapOUTtAG>h3nv_N4Y@pCT_@uemnOOq`=E_pD_2vi@C^NhiuQqNTJ*}G;2>T"
    "a8s{`xu2Nl@)xpB;K#_&dzYd2E(6&#Xt~UlHXo67;U0&Yd)Id|G(crNppVRz^#*(_1Gh_t1tS~4-5Cfo|B*8AKV?Jd{tDSNdaRd$"
    "(^GI&1|Z{6PuU9A{l2Sg3$ux_midDP`b36BAVbP7L&`2gKJbf!40h8`cFSU!jZ7#5>L~;2DFYZUOJ+9Te~_VwY}_u(WVRbe$z;qm"
    "&sv7|RoDqx3Dm03Ww_vMyULIr$dDe$05QvOBp+OqArq1T@{!d6NPj2W#hgY4%g{ZRA@7l$U_E2oWUvO2on+3z3K@izzrU9O3X#Ee"
    ";?G}Xh-0!V@QRVhPzU_DTXu`wH8KP+**$Py7s}v_s2wOnH&h04gX}SPoSs09=qiJnK?e4he69=x+P(%Epc5IO6WPDqfqD%d?OYk0"
    "MrLQr;7TL|Elh?;C+~!YvK(^mZlmSMBW>&C;6BKmncKrcxhFYIkORM#cf|+Ddt=SY2XeRIm16Zsj+TpjBw>d4IM8I|7}@2qNj?oM"
    "0{L|AH7FnC=*r9Ia(Cv@Wu6=a6gi-4`C>XVTMpb!j-j?k<ZI}KUJje(ZOi4GxR-8b9uJ%4fF0#qK_ZZ2sBiCEa-1@GAopw#b9f#o"
    "=L1NRBUs82EahR`9at@T%F$erqq!oF=I-Efmd9~V#nbB{@+69VBL_Ys&)^<HH%tz9stMo83&Dkvqj@VwvL{EfCoiGCEpi?A0f?w_"
    "uzKYcw04TzL<LXfjm*9=N!~_ro#nf^SHMR^;3)@?Ek6wW;F$af_g<W1Ii}1i|0h35n_cA>smHf+P*migsK|fE4^lrl*#B~*e{!72"
    "hWYX*WP3mk*jtV%Tyjj|lA|Ll$ElOQBIN)%Milguf1*c?3Ig{+VMBc;D-bvo2pkF*8hcUE6*eHx6u3M#U03v@Ue*f4QN=)>Q85Uw"
    "!gZm*c~XG%rT`^cF@h?@3Up}{*yI)HU@E}(SD=Hbm`F}T6p;EU0E;W&+T2Y6TwH-urdUS9_bOK5+$%saAFtR1QiuXURpC#wCn$n("
    ">J=d%#wmb^D$p?(G%4V0Fj#@MqypHuBA$AmS0q#6DMbde+HhPUgM)~l0<A0sG9Cqh()!y9HFa)OlrV=}g915%LeJbizf)9@_aX)M"
    "E=3J@qn1QH6b)p1LD9k+qd;$1fzYJbPPU5`J9z^XNW2xOE)+k}fK&ytZUwS##SuzxR2=0wC~(Os05dCqZM7d!AcasMg;1O&D{BSV"
    ")e3Yk6}aLQX#I>mr@-`x2fY*zxF<p5sJAH46H`Ez`AMyScin=$ig&asL4oS4JX`_)_(ley{jgI?1TUp68FndMDYlOiIfAk)p4_TL"
    "EN^GZzN|}hl5zkozpKO<Q4VKazLzV<Fsla|<ye~Hr9`hXYmssyxvf#6{8rB3Zp^1|9F*u8_tq$v(u^L;70mI*CM6*I5lUPgN?&Gw"
    "wOR@ISqV;-G9JVrWdde9cq_pX8mL5)sm$SS;7BVA$h%ZoL^+3)TJ9k|v)|~YETzs-%5v`05WAEWyb>jvh)T31lxQL<O=LeyS&at}"
    "#*_$S%387&D(iSmS<mZGqHI;dRYi$eJyX{y4^os!d4y&jS7Ple5!IA9#7c}J{LNi?6Qm|33L7N~8|5Rgpp?%UC50&8GP_~9N<i02"
    "gdrsw8p<zNHF-FSd3I#elIKMU|KxR}ULW$jc^!H149!E%kcXTh54c614+V$hq3X#4Jtz+&Dh71TL#HEe93yS_yvfWiMVyBoeBL(z"
    "gRbT+CvQt0(3?CAXSls751B$9y0>}I4d#8%tS(COV074RLY@$3F%OG44|3EQ|K_2=lZUZA<NwKnBS(NJ4?>Q6rFjqtkA0Vi@z;YN"
    "<(Zhxj^aFY%8!i9Yp1Dy=0Tg1w+G^fS9!<jh$8O<_n$=aly{oBXAjQ<2|mY=2mJ8KfBBu5=hPkf*y~ab<-1^X_{n@P2n+K^GN&=W"
    "<U@9H^WS_x^9~>LVZByalfRIWU|K#%V|5|<eCF!noFB;?{cZ9=uvDt^F^sU6Dj$MnX=r{m^X$|mzlBCQ=R^HEe`r3YevZDFe;qKa"
    "GXE}f*t{qIDRWvdIR6c^UAr*<Er<Yz3(!WY{igu&q`(P-t4|f6r?O>KL3d_ToLT^kF8^J@5N17gPQfJBdEbzNSx7MomN6UW;(}Go"
    "wtPy#1}=Rlfavm2dqE)5hXTMt-}n?r5E%;4@-B#_qN;)v5GS7$fb=<_e?dNTYd=(=XAUn53Tj!um01Nyq=FL*kapZ^F4)QFgrEQy"
    "bOEa90#wljNUa`(6dWX<UkgA%C_rLba1PSL9tG$aSsgC8$~|!l@W_e+Y>y5f3LZe`UVyEz;BW563n(-TAdL9!VIjI8cbyBt!(4i+"
    "urIUflUz7}d5N40C(^~+g)=aqH>_|e8>)O$2%J>fx6qe)NWK(?GnXfC3L}_(SyW*xv%Yt@5cK99UWJ&K@%4Hkz}tz=g*tk>xUd2v"
    "2PPH*KD};L*un;{+F1A#bNOXV;c+(g(|?5>tZO#E@FH7YoL6{_4bI<Lcn1?T|0sk?fBjE|PnpB8r-c}>J84qkTPR8YF8n}M+f<#H"
    "M@)svhSA7ol_O&hQdFIpeb%okFE+rmT-BX<SSeM&^i;^HRq%&j@rMeCo~l31U8ovJmts|5N2uUUuEHha(V!Yjkvmn0`6|r&thuL}"
    "3bKV*H48^iHJjPAB&p_unKDVWknEjQ*qv2C{p#~n=q#(?f4rzlwGqgd3avmDWIpbfR3VK0E>?-T2g8|T_rofj;#nJ2u*g&)_^1G<"
    "s8r1LLb?hdkqRJ@3ZY$vlWy6fs$jPNb*O5X*T1Byr)dfm=whlS=2SmewFA?%^eW84Sfo0D$&FGK0=Wu1tP1g4h0vlpO|rWxP@hz2"
    "9;uKqsm?RUmqS#D<Em@SW9AXnE#|z8sSt8h2sx_zm^Zy%1%oCPP?g}DDl7}tOOl>ffsCiZsyLpnddoVGc&|byP4yqy+$=&f|HKJg"
    "=e)(?MQEWFAtV*qF}CbOkrP>l6uD4GO_3WOg9%pSj3V$;CcZ6#o~{Tnst7Tv2r;Ut4`F&3D7;0mPdJ-dgpgkZ``R0MMc9IiMlklr"
    "qoT186&6i~`mYEZZqYnk{zVJ9drP4MECS|Sv>fXHq7Co_C<1cRzfTdSjEH9!1#quH7pf?PyAjI07+XM51brJ`1P6qocnr%OT?9&F"
    "Qs1I9?j_iDw{9x}?ogD)X$6bWweM1d60#_tdsao?&n+qf*SrX4s0e4MNYC8?x3AO7qH6A?_1yg?*7f7&qGocMTm+xeB1mzIP&^jx"
    "<etO4iiOXLI>@k~=sdZl7hyLox=bUs7oqeqI2PTYmcd1Ln5|Pv5nK+PMirrr#ou1^hTQKJA^aD^3v>9_VuT>u?#1@hFR&QdXR$Nu"
    "aVfXh8-pB+v4o3p{ED%Ri;+?mBc&{!%j;E)Ic!x6i=kRB1{0zf-P~gIfR5)Eb91GS6r;2&7O`$#-xVVtERF-fzq1&}pcpH&I2$8S"
    "4i*FDD~3iZJfs+8vtrab#YiZMx3hlJZWZrkHut2(`!NtGsu-D_c5m@<)+J;{@oDs=ijkp@*;@P?(X8Ujum%h$zRBFHh8IJ^Qj83}"
    "_zrXRxl{azImP-F{|i{-Lh&2cS^9l3I+w*CsQN=Ou*_~<)SXxlqmP<s<ZiVM^(<5av{wV)I~cEaqp{&?FV@|5xf*O(xBt{wP--+x"
    "BKNDYqSXDVYn*x{*)*!B0pi@Gp2yupR;^yZx|gk0V<z3}d+PPLk0Mx&B3KQPrW&xe8mY1xIk7sHb$dNRjZ|2j0VUWwHDnsat!hjw"
    "SrDXFu|A7a)FrHk;e*;te%;k|OdC<C218F;tj0yEZX|EH8p<cNg?gCPEzGASN!>~VqSbAT{+XdhTVsN!8cRdHlMU@TUA>ojXR8s$"
    ")dyhm*;Rdr&KuMaY^nh=sE<<V8TB#dZJeP#4x1G938?C8)g5%}p!yW)BGjjuv*$bYZ_LI=uD(c)O=_fQ>Z{E4*8ys5XUSgbTeLJ)"
    "{giw@snIG{zoaFVYJ|?0W;HHlHQ>Hco78BFtI<hJdawS<y6T=o#>O-cG|<0{yrIDn*I>`nz+H3wP7PL_#*MZ-(xAh+W{Ad%KDTPR"
    "vHpqgG(DJg+25Mp0DNX?`al+-=}V)0G(PZP)*#W=APdoOhRhnwfzV))YS3-g45yA=8f4j+9Oc-g8BL=?G-K#+riR<pmuir1Yrxsp"
    "fS0P7%)J$DX$_n;o@wUM@7p!7)X;#2rop<_ETX61Xh2iYfTEyTM(HLET2Y!+%qq=SgOjX*Dns2#vz2DmX?(dq6-4Gh4Z?#aggFe#"
    ")re@%c}*DW`MF9XL6xWhyrGFlZm$6rsmW%ZF^@HQ)c2tVtZ@wjfCd3TQ%+xn8f1PNWPTd3$21mZ+q<U*NWKPCOie${kK6~~q-yqa"
    "Hx8p5(454}k?ClV_h}H9HHga^7$RM-)Lh{{{wjG-)j+PO!9}9ELo-%s5S}&nS<kR^4MMX98MX#256x5PXElh>ntzy;@Qnr`TJwh4"
    "?7gkQ8Px!~{qMd8SI@E%4a!z6q!tzNz+|jFwFuK%JL<VuYmf9+3&o2Ta$c<)@&49=N2mpcP%uLa3_;t2do_Zzwh#B54;blMoH8vg"
    "r<+<NklG1sR9#;!h-<IrYH?Du)98v&3wpU09tjg-wdk8fG-)yZO?X4Qh{l?=I4jx}xFEGiFSQtF^QeawAe43;hIKV-aelNLq1`^I"
    "-NM#BI-o_(q}@vC|7rc{?saVdZP=y7l(@8I+8}1V)U3r>(}v>K?^+47Dt)MpAh*NXND@rcMv)>w3#T}38dCnt+Faa%$XE;hrWPCn"
    "r*<ts9c?in0<Df&3p}-e0kyy)w3T4TKheVB_3v}qYH|$H;*4s|IB8l0acv8Ctk8?g(`XNpLtpJto~O10tx+vJth85{L(xB4h)TO}"
    ")Pi{O`k5A#EG=S~7BO4<KXTZu1%#mejMBISjM@^Mff8(#CC-#QxWpYMVkKVCwbqwFk2m0YNnhsN|5C{SM5+=T?vfGM9ZLWg^nFt@"
    "m8MmcOvi+rmXf(hV=X0^6f*E;3CxZ+dX=o8{pU(nV_BDMVzYi6Tk-?z`OlP+t<-$4#Fur>t||#7wR1@low!*7!S&hAB_+)2xnD^Q"
    "*BdHnfLTfj>Xee*(EgSD1Vu&(>cWx}P>htEW!8%alpuSo<ds~b=^iCW!dB;$yoZ5j$p>tUC8$Ys4xl0E9BJS?of~X=bYNNOu#k8~"
    "I&4dMI%Hisgk#-cx-8V8`QNfqHxgE%IuL?&xW080xjSgS=%&LaR5yp5HtWEx(Sc^F`xa+Fw-QCQZZ&x>(xDd7ZAPxF`yN%a4)i>o"
    "A9@WXx*(brro*Dpfp4M{(XyF3FiCY%(1~@4jO9(zVXl~ei!PVhUexL^uKMXfT|RkP>2NLU)MV+S!^N!AlS{I$l-Hrdn$TeofDVHI"
    "bk*eItwS`|fnlI)$8=5|c-A_2=I}P?(3aKhBj;T@P_uMDbHn>|P-wqR)SU%(tAm}R4*R<fHS)G^b$8J6)S+>u1B{XKv+fc3uhro)"
    ")`9ZN(?MmUdyCkh`^bGa1mTkXdN@se-&t>iwzVGeG(F^LdKa{<^&V)`W$QuR(ZiVekRF+o9>-VT6PKkPyPv)v+WGn+#P6X8l%XF+"
    "qj%{!ZN8g+ERtt`{X}M4G*dqrd8-~5tsX~RKb?kd)6WEqtw$$YKM%bcJwmE}A>-}-Rlk&s4tn%~Lz?vvcFw%3U&Fl>m#cmQ-N?{`"
    "`KI3tKv)k;2|cKPdVlT?z(PGhW4!>FvL2^Ik3Cf{VLZh{y_7s}=p#sVRu2G5pGaPz`XuVns7Hk$U!zx0k63*^@z3as=)+!p30)he"
    "FJ(3dz4ZW>^sq46y+mI{y$bcU)awU*JxRUvn2oeTznxiad!k3GrN<2Jk9qo^xX(dm(h{#fh_Pdz^gq+UdOdbh{Za0X$7%m^{Rwgi"
    "(*xVkpW$vmu%rKthP&v0$8>C&{wntvFpl9H^*CvI1YSKLMExU(RrN23cU%wdzaFPe|CYP+k$V^h{fXZCuP{C+g{HR@q{~tp8Zf5R"
    "0f}EJVr;29cf$*LVrftA7fx1bUvm1b)CYNG=}20!s&pa+>PoTGl}={X6GoISBwchVvb9q9%p^Q0U4<1=ii*5+6IMy-56tFBb}34X"
    "QUu2Fy3!Du)U#AV7f+N%VO^AhW?7nmHBkyBRB0x2JDpIP!#xf;Mtv!8j#4xXf9zCRNSS*}fpM3rY2b!ZE%onHTE^WnQu4J@tp8Fo"
    "v*9UAF?lU2sMNw7o7b0Ob1Q9!<IvBgKhm(IQb?nMTS|Wd2vd5P`}GTun9@_+uk+kpu%`!XEB%Affs|4(gq~a|eF*!dze_PiyW)8%"
    "fV@&*93E>*|6vX(7fOM@mSPw4aW8#KOOs1+C5$;<1_om{fbX_ve=Y;&Dp*`*kAVXR${fK0E_1?!$#2VCXy>#t9O5!J+WAeHJ9<$6"
    "ly#xJqB6j-W!THgP;->^q-USXkeU=1mG!0Xx0GR)&$m?851>vN^5!z6B4wkPb&vnb5R%F!au4H7l!206h6|-^CQTn(HixE;Ec+G_"
    "xeRBeY#DR+9#yu2`W`D=Negb3t)ew?Ww;>9{D_xT7Rc*U7EZj?Wk{;awqaFj%5YA~AabrL%iw-xLA_Rn092;IE0Iu?>5133td!Xf"
    "aw@|h8||{PD(+<nL}d`a_8V0O|GTnA&a1J^f~~m>X?R&XcVidz8C-UZSxvPrgKoSGE4l0<_xKeUz?EI+{<k>%{ff)}B*#C>{vwyQ"
    "vIo>_ei`EU%%96%BBYnSA=mk3Fs>;>EH4ATR0iT`xgE3hk(WEtYIQk+PdQM!awG`lo@k$5D({6AUk-Gsd@z*M<rryIQ;wXVd@?|*"
    "axmBh-sSV?#+vePm~HKa@@0tc<yg4o*zd~`!pkwr_DQ)f8$IZ0c`*6>Q7)wQ!^$O`X-jzo_fZH9<w(EE6KUP7@+@X=f4f`;#H$=M"
    "k@7-p#pNYHyvhw^wX7U_cX=hgZ8->(6RwxnQMcvgI8fyl?nW#9I;|We5q(4XAxzkFD?b5TU|c!6F;lviUuHJ1yOrZ0T`z|cviv4~"
    "&;Tt*+EsoVL984VaXIv9<rs@y{tSTD$MP36;7d7hP483XNVm!n0?OZWeXjD4+<ySa&Opcs4AzJss|}b~FumR2j*{PiRcPpn^I*VI"
    "H1uI(Mw$%$Xx$aVK=L?lfcN|E1Oo^sOMWqorshJ!c<Sh5m_ZkQFo0${cBKKTdjm*{f94rr6YV?A0Jy;by5caSVJ(7`0i}xpla|BA"
    "8~iCc%n-~yCZNCG7y!>1#Q5(mGQiMag^wYQS^p7bK(+h!e+HCyhHQjH1H$f`Btst3`mqKT_f`YV9%87#m21G&Z>S^t1_P$ezwcvc"
    ";T~(lb#2(g;d+Ms_|AqS=tmeJR&y#boM(1Evkkv--xumM1NxtaYutCn_Gh!laF@JC8gN7ne<4LNJfH(k1{~9py@nUezGAfj(utnS"
    "44)BCDtN5#{;UdHX8*H$g#)M@eiZ=Pw)Lv;LKE&yMNim2zOR6n*RW9)K&7_ctN^E@0>|)WSj7ltWe`?iY*n`*6(ASB*jh1}f}<;D"
    "GMoQpRm{co<ce>=ClpkC%ldVsR`}8~_X-hnS?*M!VAh>mD}YYDUr_<Ixh<<eh1Pd^#V$HIt>PCtwzc8{wQsJtLB`CAM{p>AQGxl`"
    "Aww%Z)8)2GE86+6(vEqY6IFULTPwH9LFBizat2$SccpSJnqj*u*E1@dSGfV1OeIL-mA+WXl>%f=m8dc+CAc;!W0>2)(#ll2A5oc2"
    "=^rW~-Oj76G*jyRN(-$xRS7$kPA-+OiimnqiIT7q+{>t^m2gp;IHeL9XyqlMx0NXQDz9U4o~yi1OZrwmq~YT$-_nng%Fnd)o2pKf"
    "5LU(G1;JQmTov}FD!33=p{%Qd6Y<pRRh{YR-YR%#S9vpD7niC5a8^B8g>tP5#v+FfSB;>q<EuvUN~+*ZRW%wv(5+Nq;zkuxxT*={"
    "d8G<s_$oLeR!xSAstN(KY6)Xno2s=Sy{xPPC{w?)3aoes?<z5kTV55zybk45B~#JNDs(ogRG>YZt3a-KUsqMbZ0m!nc3|w-o~k3v"
    "cISnvQzUh(f@GFPRNbKjWz}<LrMpx0mKNWs`b>taMjo9iFxt@24x>9Y6d1cRhb#U@@cXx~Hjbj>PDWsN&3Yp$6C=<g<1AiZBcitv"
    "s@JjJ#*H{DMr@`3Og18WF$Um38u>UkMkJHQ5bU2u5xEu{aUD$?XpCk96&H>1jGpf|CR6NYql^;+8w=3UHx?m@F+$Q|L~qQfV|Inr"
    "M$W_MgArXBV*_*OmSVKfuvTLm(kJ6~#1|t5nHxd%H}0W1V~r>gjR(ln$p{F~cnHtnG#inx7||s#!qi~!RO4yXJ6nvuQI`fIPPOq0"
    "+O6G;H;~R4AtW~b$=$fmT!+mvKB3jajOZR4Kd{czqD=@#Ud|>+ZJbA%JaH&ZP{%$rVH~Xq>_!u^5EJ6K30x#qm<eHs{cb`rZo-K+"
    ";Y6DNftqlVO<<mmpJ$pu8M914mQ3^M%1jej8Us$4*3hZ(rj7WUCXD)+J<JqBTke{~)O(i+VcZ1i`|km!M4DZ1N}^Y{O(4jbQpn9>"
    "%D_?`X##<%?I#l|G*ceU+-oYN5uPTfwM^I-O{iCME}O73n)FELOo;R*jOa3%=*+(+Gc_ig8n}ny2)ir5)XG@sP*Xc1m<gQ)(=P7D"
    "ZVDe@LXK{N9#ZnqgqquQmSQ)Vpv%7T%!D9i!r=Su$tD<rnBX<KubT;NhqFgb|1erG+l1b4#WT}K=1?DB4LZ;eO|=6RxKwwh@*&k-"
    "Nie*+2d{fIa)`UDs&VYT5mk?59{=d8$1yw6rfO&@=2XL`dH$U0S&-vZ19Pfgz};BN>sF26{m18Ou;!~bkpExR8v&Y`s$(Gvtwt-o"
    "8oWXKSJhC6%&VwYGuOhv>T+80zPgT<4z1n^p@v`eZu;d}^-<P&-G=ImU>5{cUt#t?tf>B*u~`$UF(RYylj@ITNv*MF4$9^l2TGb&"
    "14>Dst2LMnb}+vN^Zq8>t{F>zPpFv%9_Qkkh4f2f%~Cq^ss?h)1^sH^h%?_@17^76+8PmMLR85cR|B7;??%<cFzbDLYA`bFv13gZ"
    "Esn1NId0U-nj-Gc>1p+v8d%`ez;5D%LyeiX>T959=-jmi6?9D-voV#|pmwVHk^Ilrz>;iq4HkV3dKNX9O@C-k4T`9mBV>EB21~x?"
    "7hX^ew7WI%c<TLK&97t|SOdEgo3}NbGtkW%oUX!>nwu2#sRnfF?Cv$s=`TUeTN>wG^NCx8HE@FM;bKO1ICs1mJBPc!xjRKD%|6Vr"
    "Wr-Pb)zv;`ta3AQ7V}u<B%5KLg#WG?eK7M(cx{|Cf6HuiX7eKE*+Xr{93k-(GdfDa-<daY$HweWA)Cx7a?Byj&9~khMzTR>3A6sw"
    "(JV!@FvB`%<#cm2XrleiKoQOHbnuiJ?hh~Q%~<~CRO&U(3{26S!K^P>%vmUR%wV>e<tWfbn!#@~=V6}j3A2hhb=qcDGl#>rW=w79"
    "GQ<pRo*Ba<rO(W0Lz=58%-URsHppCaGxK=%%8X1W{g!zbAk-V?17vr^3|GB1M)N7|51gZ0Z_JlLLhEKmg|p+7`8ooY`3|liGsfyP"
    "H<};Pxp!tv4%ji>j0W!5CNpwz^S{j5F4K(8mu-|8-W}$T=#33Cf8ySSa;IaX`7188T5Kn^*4zz1gtZR1>T0p6EL&6y<iFOPu@UN8"
    "*dEp*3#vu$rM5qHEUE>xQ9BydVeLdLgxaahG3##aJY4*>3u)<=+9j}s*;l&~g~EYa7zzDzq1K<Omez_e+v<32G)ACps0CvuV`FUw"
    "jo46|LyN6z;e!(0R;z)%{GHlT3W%wNcUs1uwT(0*y%w2r?T;iZtVOu3g~6EEv-W2)HrHaI)gGtPziP3{+@IGXd9KBtYL#018+ATk"
    "iwvgrckTv6(~sk7Z;`pK7PVk4v^VXh+6T-dy|wl^>pc5wE#RJ7)GtT>u6;|!XSD#}YCp0r>9=eDqu!%xVZ&65e7X+wIM7>qeX4^q"
    "-HfO@2TFNa2l%bdgW}iLc~Y;_b?A>gsjh>U^z*@WU}#&NszW>;ysi$bv<?&O&w1BPX0}-#b<>&Me;#!RFS8HUAv>&tvz1SA9cuQv"
    "#q?rI9e}pF@0hn!avg}ImtNJaXMMZ|)FDr-!)Wdkd3Er3*mI%|m1CVRzFr;3P)9%2@hNR}9pLXel<Re%o9bQaz~-)tqTLyF&=njz"
    "Uk7&7n+bI&9qS5^`qioER9PMPmlfygD(FIT9n!@*GYxuL*FfVs*R=pWZmT;)zP;<t(}3-D@LsEfcYjuR-CY{Gs}6Dlr#*FF*=qHv"
    "dV73YeP?EMM^^92-Rwrai|bLa)njX_?~5Z?@53vpABw|OKZe<{f%O1}+Z6SH!1fyJ7eSU<zk+nv>Q^H*t=~i|zNz1W>~K}R9}Q2d"
    "51|oW^<v6@SRc)%s1DX|<30|QFR#t@Km-51R&Qd~=K|_mz&_Yp-%fFx>i6)*)bFMLcGe%K&$sJ4u(ay0z#*`${uXl|8eb2EYx}19"
    "SFC^AfO^b`Pi*K!&g&Wgi?{sI;Ktqbq{Uwwu+$r1D(!r{0WHRcepJxXfD*F-B(;sahLLpeWW!{dBW*zVRn2HvL<e*Yi|Mgn1InX@"
    "b+o;u0Z8c3#0F$dGVcaonjGE`h!fQiLIq<RBB{u&0X>@jsSPlY85hui4$Z5K1|==YZosDTxKBe7X(}7aN%LC+E`h$68W0tnjx~S{"
    "n>4oJ2yIPj0HQakv;n?RRxcWELcepo;Wmvv+<>*+fB_HtT^pWa1s-UCmFD+n8{SaL#s*yLw;C}Kx&QZ#SiF%>8_@x11i^FO$Hp!+"
    "W_zO-nDdR$hjbd<2<1`7_C|EVV}ct8<A2=<`jb;Y<4DphYy{<?pJ(GFX20R@M%2}fQ<<CWZR1R;`Pw*}^l6O?5C9sHn>8*YXI>+~"
    "`^J^bHpQcHEtw}aLS2`2x)BaaI!hxgljhepg38f|P-}{Agjw#PZH>t&(pEI4U@~kY>YK(aqPWH!JkJ{QC{x;qBvUuPQ45~kH;v%W"
    "%o*GW(o!R^n$yLNRaE+4qmg?9N^P6eMsU`rOlSn`*NDBVv7K4Zyxh2x*;Yg~!svgYTO*pRjVEdTp~ee9avBj(cfM}~qmLpR?^2Ji"
    "jgPrsK=&G7FsoEm<2zctr|~`a7zTh%e%EA2E9W%<AI&IeLdx9)e)=~FO?~KluO<{TO#`UpWYb9I7%FNS$6Tv>HBDvqAHO!uVFS7+"
    "G%ck51x+|aP0P8X--H#@1fTP?$4wY=r3-38ebKZ99or^<8q}`|M6jkHDjM4qLO0Geq1tGYqQ=Q-0wU1_S?aO=O}G@AmNg;mXi8?*"
    "#g$FzxM-U4alJGZQ;t;=tcImqnyM%~qY3b5QwyWm{Y|aRCcLO=JF`7JxoHn|-rj^1s|mA0v~f-7|6M=ZgjrFWLz-ZGa51FmB>gkE"
    "37J>ZDQt{Qr@@*X*>nyjh?kqrlPss{SIqkz+w>b_5kE8`scnKof5hvitGIQ8IsE3-bc>OlPt$Fh>)v#SIiHGbLNVU-H?vxGt_dc@"
    "O{m3p3~G8yqvtezWUkt2P5+T|RdXkJ2{uFiS1`KSmP|g)_Bis*4$NwcT{9*)_HFLV{erc2>-pxvG@_+>7~+ztc?{xN^JJ7%8=I$7"
    "Z&5R_(B^pvQ2#ZfZ`!<&yamn6XijxAW`C+A&Fg88yct+eGdzhF4Q=*A%xi|nUDL14u+0f<#<6aOU@hiBb2PD#W*p{0lIBEuc%?aw"
    "dF*U$PN%6mn{#OD!)7IOnL42v{JM!P&4sk?aI=azUf<Q+K*bB1fyg)Sf}W!JFwmCf4xVT88K5K0u#MR4-+YrwJDRb^nqOf+PV>Js"
    "L(u%5d)Y^<$mXw{>9VC0cup28ppF&}gS0r}8H*>l)@13+Xt%wkKcE!L5HgZw1a<SUfaPXEU1vecZ$Zj$nLu5aT9EheGFp%rSy0qj"
    "W+5paXqiXz`&brm&n|&{&clLj#<0r*G~NQ<aJdC!2h(Ybm|S04Kxwg{3a~_x>p{ylL}&}vnk9|;cv!M%MyVy6?1C-1(Bsuv6aWh>"
    "dE`05f-w>IEtWzg6c!Xz7A<!J^wCE{EoA^`Eme%}?6H{OvSMjQ&*g%po$-c_vtVzxU~iB2v;gXnp0FH)yP?T)occYpVEtK6b2rX#"
    "x?Br-8CCBsS4el;@;mn^XrpN=%Y7VA3rfqCFD(CZ|55aBEF7+5K`J@avBeq)#h4ab`sHSe6U=~HI%5KA3l65&mzHj{@?#4aK%L&S"
    "^r2BhTEMn#!PNALYg$H7vuz7xCdP`E2_!n&f}qzjgH4pbX~FcK7BH?h&uIa)bI-eF3FaeqZdppJ54WsDqkMDAIyO*kZduQ)+gQsc"
    "=JPVHC6GDtBU>WaoRJ|da*WTs+)~Iy^Qpy1;ukG2%6-?^(niCbTHsLCrK9CA4RUP(`={js{Sel26-f4imiuhhZ*N*Y0%2(RgnG8+"
    "E0y<eg?G(x-&WZBwz{CMXa!Rv<?q(+yw|PB)mnXMdQ$5U8n&qwWQ^8vXgRh{!M@?w3YJx_Q|mGsaiA5x(og<q#o2H5r!7ZXQRRE2"
    "w!#r<U@Pi|)(GxKGWp(ag)FLDXlo8^SXwcssZ|DN*j72OqgBBxX;tC}Jd0Kk4O#*6wdyeVvQ^K$w4COzYDGBi?AZ$9Q{Q{7Nak9>"
    "K4{%eg|4kY{9DmMZ{0=4lvYgboI11h8r?Y4dXH&8uWo&g>c17%2r2fh@WtKzzV!=szOQW{sN73$^Q8FnHk1aAjcvUEZM6-cUIlIA"
    "FgWyd+X9OFs|^8mc~sj<-s`qCG<Rg%_cY7g=1)F9wT04%zuF|EDr<{E8Q&JeD`~^j>NapV+rZ&$1IXK!O5d8=(y6DR4O)bCzqQF="
    "Zt$QD>w095HURC{+u)Si=Xe`tW6aEM!>Jp$vF%4X-M4Ko8$D%5+ac7_ZD$zE|Fi8PQv9|nthbN6?KX|t-1Zl#r?>r0_rlvyqz<{;"
    "_7OW~8-T|)fVOQ&GTY&C{lk)WbQjxg8Bdnc?!tQKnA@>cFP+!!#pwFJ_U^Qyd%F+q?9x7rS$(f*M{_7=Qu{bKl)P-8L1Sav=V93E"
    "@b;z9xwo%juH8nrgR}O7vfZCK*`>Eb`PXGzyA<VZJB0l9Put@lR#@Af&a5A*+l%OLeS0;tGuX7_jP;n)-pZ^8>}m(sw0$qq{PqK^"
    "OZJ2IV>JD0JJ?C>r&;IqQ`#@WiuFc2YLJVI+8<&H)UbBQrNYLvqugl!AEjMr|H`};S|f=Wx7~_n{juGab>1{{I~*)qR&V!W4xjsP"
    "?}^Xej%0B=aE$GUY^u`jC@;1ngWm9NJ3v8)|Lf?g1Dm?OFukX4)PPc2ytum*cXt@>?!(>PiwuSjw?Uh_rAZ}Cnp9&=Dru9ZnraeY"
    "8}R$y?~ip*p~-vq-Fwb=K5-1`$4*y-Aawn5L&#`IYjZ<@1g`uL0u_6^+aU|dRr4fdIoC0UtcO(gSP0UqOeG<|lfw<S5ZLjbz8Z3b"
    "*t|<2sJLwZ2)Ru5%d11K<F$ogauNc#A_QcKmBT^++m%cXK~#{<ln}tt69$Cf4sY)k0{wc(J2W%-A)mSGDTGIMKNg384>}?~gikKo"
    "=OJj+oc4sIgCBP`BnO*Z2#|@0<PccK`J4|aLeu?sNCm!K7gEE05flF(Eki8i>f0scJ2^gU8ES`)C)5?uv-3jXpZLTQiq$<ov=yq4"
    "tk5>h%{R2YjYDWxwmBoTH_`oWp@Yb|Ltf}G)MugCe+~qOPG)V4p;KAgiJ>!DWmV`rHj{<^#w?>laalrsgyNyD+Y`DO+H${8_?lgR"
    "6uO5zYFmdMWJ{w$Pm@cfb0~EDor6Px<b+<K)>jilp=ez>IP?#4__!$)1{aq_p<u>_zGBkJp-|Nn-3f&>ZC*lX2=|M5G(zhgn#dGA"
    "LzBrf;76#4?DswnRdAJSXdyW^-xylLDzu?!8}^rl)^cyiN}d<eL%}INv5x0J4$Go=D7twqP*(GR5&y>L1)}KUaYVA7JY)q=<qg0O"
    "{NN2|Rabdf0@dw#6Y%bNC@`ypym{OoQAcfl!Gqs*@M+#EvXyP%ttFeSmw8)JTJr#=^S~YB?IGJL7ar>G>x_4bTm^G@=TL~P<J|(m"
    "@i^~3%R0(?0$#yP9tP{j{CUW(zIu!I5wos;c&Hx_#_*6aH_?ulNcNlO^C0GZA>gHvt4|<LM&wz{12nb#Ef4h%PYraQrzJbzHas0v"
    "r{j1a=lQ$yFo@)t*r07ZSeec`!28DZuDpNAOS3QxRJ>Pv!W_x-WbZI{xWOI^L*Da@f-ubD!<v!ZXrC}Ya_pEM)|Mu0cMj{sroImA"
    "4;{nIFa%Uj>KitU9FE-%8_RBw3B!sAb`695+ukl=3&~d<5r(odY#A!bu$5$YG$m{;^G^)}{1LW=d=GXD+X*}Ahhe+O>u{?uH0Kja"
    "!VXj5-Hu@=Sohvxmr)^x-6G%2CSkYH5edV9kA}ha=Fzz@;G+kQhCQRsowkO(Ca3$u!?43YJROFzJM3@zqq8dPGsw!v!+11t>XNWx"
    "n)CQ+7~boGf#I%XQ>h8>O!jB5hxa1q0An~X-iu-3a9`bC6AsIk;o)d<6Q6`5ZzCL4a5xk!;dsH}7)pmD1$tFDhD|r+;io9z@uG07"
    "+-)ozbdXN#!{f+n>#%T`@U8wY9BBk+qr<^lTW=F#OST8(5q8YwNdyE)5iohX>mK0`8|={$9m)Nce?(8#RuKWWvj|jA5vZObKw63z"
    "f?(B%(PTSjS_EiFkG4es>pPqj0R;^|GU5<9-#8Wl%ip%mBd~vD?2mX#woT?od?5R7SrMVkB{+hIe-ChGL=5;y5kQ0^1k9yZ1YA8M"
    "U@;bf(>(&v@Tl(*8LY>Kh#dBEc7&R}NQ=O1Rna8^)>NTsk&a-NAB=QjYHcKR!1F#vwgTcE*`Bdmk#I|mL|Yo!oBi^S?8j#0M~-5X"
    "t0KXoZ^et8!TMB2BEn?!v&bD#5&w$Z%hshwg6JK2j16*$ya35(<V_|Y90}R>(<6~@sJ;EtNFMop>L1AopH4<1{%)LWBzCQnD<e^y"
    "e=CV{BKO?GQ3zUC6V;zQI?arlL@vh<N6m$3>vq&~?ACXq*0akcQTqWOMjc`MCq^A*XD3BnAv@mmD0FON{)~bGvi<TXXod>MM8ORH"
    ";EpH(Io|0Lg}z}uKdK0~C+Z*OvMRa>xqotvwqZS9MdK`tcEDweb_B5@+Lvwr5go|lA4LODSw1Ox03><QAS?|!6Frg5zY~qb;N>f#"
    "=d+vNq8H;DMPubhuVA~6N3Z98dNZp%6}=a#yXb>#$Ajn#|NlAEE77;fPIDpp0ZeO8MnB=c^C`5F(HPxEKgWL{h(%-biv~d~8Uspk"
    "GzOH>Smn|0xqs?!O#Y)IV9m2D8iqD^eWJ55$&c0`3t?cikppO>5qncGHpY&8BL~H}u$mSzZOA@#NlZr!Lt?rk|F1CyRwnH>$4q9U"
    "U&hQ~Bl$54S>KG9rP#k?HnA^uG4NkrC5zd|D&NE$W}4q(z=9wBE9Mc|Pi__Sm=*Vr0eBOGS)XeROxneFVo*^JUlGG&I}XL5rMuA>"
    "lgM1B$6(#XB-z}H0lPRx#<up1$>2Vl$;S4J0na5Sm+j4n(IQAZFs6w8oF1cN4uTkr{9@3v#TdE2K!6ofi72JhF;yH^5Mv?xDX(Gx"
    "m&G6iao*9G|4@g;GVTMc9Gqi4I3zc=B{#l^ZO@G_V!J~<*dlf)=YbeIl1rA3oxuL=5evX87DxGg``F*u%r~)1u!>_5e7){T>|U0-"
    "BNn*8=`OKnn2%2^D6O%V$bDgUEP(696bmv~>`j(^Bo+bRVnHl+q_KNr;Q)6lDfR<(7*QPyvP0|_c4B5M&!#aJg-mQT{vU(3AQlin"
    "tb}bH77K>M_m8o#o-&+>g?iThW^6gxcnpaJesU!!_AB|ndm4*#D$X3|z~=Rj^TDCADy}V4+>XP&`?W2u9}St<Gj1TzgU@m3vEqW*"
    "xi4{($$tLEI2h=~Eg;)`+qk8mg2Z7$6}J%>l3(0m&cQS82CGYs1O0eLK-^2RYxXrRhDZi~6l{I9ae3rc@ONAxj6R;lyOQIyckwtC"
    "P7IER{nJHVJj(faz%l;?#Sdnhf8!^Um;0LdDco}vzma>c;<w|Se2qUyj+>L>FA!_#9FJU%@-6Yt5iH1yf6umziO02x{|p0<c&HG5"
    "yo*mD=TnE{Q&`r5cpPTK!{dRQ+7!hbaceKfqnnEV2cqc6_@7|0#KT-NfuT)L0Lv+vmjL@`=duJ(_NqF83v4={0Q_j^p9ui^%)=4}"
    "<9SLL!dhAqkY<p8)SCpf<_V+lfF*$6oB#kcVH|n=X-JrXDck;pC2aQ5gteFkCTzhqOE}35{}N!`@3$xc*pD_K;S+hf$0kIPTjQMs"
    "F}XG!kdVcFBVv#2GZIR1*e4)X<M5A!a$+P)_>Y`=kLG)j=dPW6PwX%J7T8Pp{?uaWG=2c<6VC_R*#8&59dqOJJAgUE??U$0M||{u"
    "5oh?|?bUkmhmxbVf<J-{s^;UB^MTgJW$-7$@UNVY3EB)_{!Fr)vzCvW&7a5p3lQ7z7om~nFJ?m{`H<Z>Hs`M(muX}9AU`f#%LiYZ"
    "5Ax%v)%<OEO!&K?<__W?<O**7ac)S#2PAkjoqrhunZNiCIM){bQ*1Q+SFi=(zr$w62dKsW1VukT9M_f~$^1I=V{O*)F?-}=S@Ze0"
    "wtNBiBY5QbIA-`_?k^dfMGGH(I&;?WQKIlQh)Z3@&nJgK9v^IOK5F>Cs`;hdD+gDKU&j3_<%lTQ!LPyA!mne0FW`eW!N-Wo<r*LL"
    "J^vs0oAJ@M@P9JizlrwjpQee9`0+$HSPuQ32u;|!5s9sEa}wdhH7+|5m-bD|M7VKXs!9YVp4bm}IdK^G^^x3%NrcWh5hMw>;6y~p"
    "ofw)p554HhL>#*AZxSJEPF#WOmAHZX0Hiw+<AgWo6SuMc2NI8PW~hmvN+q6R2kH~g!5Sv<CX1p(nEjMYNPNZNpNSwrSw<y>k?pPZ"
    "i74RuT}XtjKvZrb9{o!T5)0T|eIh2YiLhdE{Vx&F)U>{d7$Q#aN&FA`V}TvJv`c`trSB?1JGR10(48C$NYIbHcND;H*JG$)G#(5A"
    "R<i)K&cBKTQ`og9g4tkt3Fa`r0>J{Cbpk;60<hEti<w_D0Xzx?E7-ox0(9PjHEek&!B&h2+y$s?HvSX<coBg1@p*;-LI(k)IHsur"
    "bf$u%Oz$8#!G^XGT;$SI1eYKl76e1$vO|EvOz;N)yvYJCATLn>b(`QBv9UJ=SSmXNG3>9sf<*HC5-yOz(!P@bnzfm30yXD2Appsv"
    "w~GKoWr2}wM~)Fxu*9|k6P{-Q(ljr437df0YAb{}!0k*Suw$V+?&Nf#7r9o}3qdLpq7OgYAjDR`x}OkiMxj66p%7|7x4(q#*zt8j"
    "c$1A^FNCx~2sn8}n6L+SU?G-(5E)rod*LwleUNY@D{T;tCC8hwLe#E1;)MwLXtzm-Ije9XE~5|t^5z=hGB$gia3yLWA?iUPa=uT#"
    "6=LKe+=i<!M1?Qh4VtbH2&oW)F(+@~LFj6QxN<@;NOR5!F~1WY=YAS!#;t3@bKL7dKWO7DgywBiKjD4W!(I3inKG5a58yfrzW^Ew"
    "7V<y}6hZ*&5+h82j$naM$bBM-eOo3Jlh1_aLd-MM#|z;SuqQ%jWTUnT5rsZrvak`2-Yelh<TToxWXsOQCb?1bHI7NmvDA_<AxVOc"
    "HLzz=AiMfL2_0_|Hl1P9lKP+*UzLOsGzmh<)qY8%AZ0$DG={Ccm;`IxA-j@hkazPzNps15f->nhID;HaT26MS2PAE0pB^M3_hn4e"
    "B-r=7xtoLp&}YgdER@YLNuX&YVJvx5krYgh<p+{5mQTVc^6iZz;Bn5uNq9saZ%q0~HljyKP&+0;=wJ0ADT-Q7a7{wr-|%mefSkss"
    "Cm~2aU6BMcvx!HOvRLV*BrKpUmy!&`juj+T!##^7HL@w!lfJUarAa@?q4ImO9UJ^H*@5*8PIf0p(ZggcmLU<zAQUHeVW&qWcW0+k"
    "lVRLFYH#vHT%+U}<Qla-8FuCaQ<7IQ-`mM(0+MmFlkv<a?_^zXB_n0am<+5Y`8c`C&Ll%uTe=__8>L-PGIVLvz9xg|T`@5^9%Ra7"
    "*b0>_PnHsiM<?sp)`iLCtmlDb6L~E8lKd}u*c?p(JxM(z1!=Ipn^M}bU;R@ClC%6l%5b*(QwoxldaOx7ZSr__3ObTYbt&7q+COCv"
    "JGCqYeaG6s6j-fo^G<n4P4(APp0jzAQcxwPpg2tV482lHI2%}$63>KLDaf~&bR|WI+1>RNDO=km1;^{X^C=o`8%Zg}Hj)BmKuR4s"
    "nSxTjGPmrMZ&>sxKUk}#DL-x2rD8^#YKM&^73kO77pY(oKg~~V#y(Y~f<c@L^dz+n*{u+#wqtXBQ#*4nJGBqnY)$RU)W=i%bK1dF"
    "Sfckhlsbi6yR=E23bkM=9<9{5+#eP~HkgW?DRm|DAD9Z}fb*wR;3m_$r=A8S>S`+d^IUtU0v_3%mHL?4I~+}Y!%m4)p^Zreu;US("
    "8p9pFsRAeiQ<G6Zq$;@rA~m0Fex7P1mvgI9F=9=vW4V)3&D5b~cIsD_=%4xnhh-{|?(P<mJ)7?@a$qBUM4&2)+?n48kvE4JiJEbT"
    "tq6waYg>rGuU8)x1ri%DLev>&a-ImBPf>UBzyG_aFAIGqLWJ_IbkPtS2hmVY-6tB2V@oua4VWvMVAEYRhod@(aF{s%Cc>dSI8wBh"
    "Y!&N7ySPD`2x!=}L88N$@4Ob_91$T@dyl>7BJlAj5yDto9~a>$`FpqMAu5{^5zrx%hv+41{$7M$Km<T!<SWr9*qx+^@bHLmQIc{+"
    "Va%{bge#+*A&O(;zla3XWpgtThSs7K7`=5AiI~2hD4pG2Cz3H+ohX-m`CSA8Sj<>aKC}H>R6urFO++Q+@o|jEgta89!B5sgBPT+X"
    "!0;QQAJELD0WZ8)n+8Qfnj?7>u1G_~TN)PhhriN*8>IOFx7?fNOAeVeY1nVlT492a){aG))36n%0Y9wqP3yybZUCFwGY#l=+9dXu"
    "JPq@ywE6IQOIyemHm1SEFL6@ZW|ZsA(qMHyGc0XCi%Ly921~sAX;)$0R*{A=vTge`WIwCVrM+Onyfh$YX`i^2k%q=d?UV*gyVRV9"
    "lq8==X*q}o{Fw&J$AtsZ3R#^v4du4ig0u>Ds%0AVFllvc>7X<-(zgetAtwCVqBP*6X+N3yu^85GVn?!jzFmxg?YN<0oJ3*|_#x+t"
    "y}9#8+=6Vnc#A>O6#H>Uj~FUZmM89nI`DTfRH5>ZVl<7d-ih%zOy40M!;!zllgVbwWbsV$DO@aGNKWZqVoZcWzKYk7gLtZVBZ#fy"
    "tz?%<Vl0zQ1H=c|uO#s?m>V~UAptEsCO$__!y3dF*~&TME6mp<Mnr9RocKDq|8YQ!?nHcx<<At~C8w%(;(P4EOYwbbd#i^StLW4O"
    "@niB_|4s}S4e?WQ$(bicUp%;{_$6yQM*NE0v!leXSy)dorgqQAiGe)oR*6HgFvI|&+J6v7Km#VmY2-9r4Cakk$ObkQ!`fL;Ackeh"
    "tJz}o@1kHa$i(7o@`~Ri1{kMmD^`(hWJhrxlsRHJ28q${WVwk8aUhC|fD-Q$qXZD6=M$HLYb-8@hS4algak|shwKPj@i#7?So|;9"
    "ei|dOVMELkaMP^G5=Rablem#fS$_%0+Y2s8e8{oSdI^BtK@zw>=kJx^c$0L)h9&_gTQU;1n=d4z*v;+|kRBw{sRgZ-%*AfHNV16O"
    "I!Le+Nuc_d;8-&zOIAVvFiC<#Kmxn{Eqn>eXUS$RT2r!}-3*ezuP!=SvX_M<N)F&Om*A|IAoc5MvE&qMeMWK?E=?CCuq~L_QF0w-"
    "Ma?C5akA}|K-ONxBv2(t9+Qjj0}1j9U;9X2vXgfuZ;5$smtbHj!EqQ?B>6&a!oMY<<ZvKgf?<UujO==il|-@*c9Iy@Yn~*IjdGXp"
    "VR|T(2*Hk(z=1)M4D%|r1jbDgh;=0xjY?EdeZG<8k$r~`60OZW2?&u@-6h3nU`9wF7ENCyLD4O#M*ShNBJWZ19cMr~9_(}n)?#A1"
    "JNKa}YJhY+$LU~IJWg+qBPTH(e(+1uyP;G`hYQoHsPv&+eUd(s>})TjPlHE)I@*%-xvYPebl{`0=h9&V7&;{#*Yrux^tHfoOVc-!"
    "%ckGc(QltWmVSub1`SL<4|>AT^lRjBlBNH_w#`j{M2;KUr@vrJI;DRix9p5`4C>b1O&5@7<%@JIH=TPrX6S+PbhH)e`JAFY9hG!?"
    "DfB|=ChQ^Ua6ovyF#TVy+>tgxxg*7KCbehzzEW2Rfu!8KllpKUT9DiB#Zo_VyV6(MfxK3Al0tVVMUwZBiBc$!dL&CR<&?rLsmBi~"
    "Y`eD3lLoOJZKdeR5<;Yt$nM|s(%EFc?u8VxG?|BV9arN@w*b3SNq4f7K2p@x(!C&<mP&EHJ?JGph9*IJfol?^cyc$jmfm3>Crkfe"
    "jgzDZY<O2Mea7m(O8??s+6%Is*;R_g@g-6Eft=g7lwy*;DOU<D(Y0k#z<knh<b1W3MzOO_Qdr4dULpknRGN&kR+>h(ef3hH!<8?k"
    "N~T~^TqtQCId_~UEksz>A*r5hC%uuDvz3)n%!H+Iv>6aBMfrFwNNOg}WjmxmS)>R=JxNj!<fIp5$j}=lk^vpucuVF&K38wanv!4U"
    "JsD7RSu67GK0}6qSdgp-`x+$cP5x|^41lI=DC3`(!BlBooNNMs2$O6UdFhtO(3r@;R@t;o2BVD$fX<;g7$Muqk`BpmnJ!6XU~7%7"
    "mz`pL9?9U)FFQ-lPut2aKzkwspGbC<-6)gYWJVVmK-fq7Wsk|u$z298rm?pSe2hucWSEhuDrKP%;6=zH$+dI249B1h4~h3q8SwL8"
    "yJhL**48SMu{Sm{FrsD1>F)nhhMewW$7I;3WJQ<>jFahbA7sT8u;-Hu?gyt6WPqk*FfJ(wmVx>iJ4aSc{xj=kV7|$~NdMAA_7!$N"
    "GUSQ=`AYVK^_&FZK!C@v3|Mv@JDK4`w2v|XMgMZja3|m6M>9Ohe$dK{*3fliv}fDSW?&GUfu1#Mct$VeD6Y>yO`d`0tMjXjVOZnA"
    "8E_KF+MY3ne7b$f07Enb_{-sU88cAnW&jjz8j`V$d_THpEN9NwGcb{eZkw^5?ApD{z!Uf5Kn4VTs*IgD&URz~-`m_gV=wi)IyD20"
    "$+8O>msss@8St%YUXbx8l8Q4PLWh^}0r*n}_9Wk)8PROP#f&sm1sM|VD+)GyLI#SiG{1~OvLCuTqXO+vMhzR<JEM`sR%U!>ecxr;"
    "fcl#0%w})O^k7HMXL>V1R;EAlGBQDO$^>GwEitnTHM^aY*%N(v=0I!+6Ek7zw)J}EXgGmqjwk<sb(z2@oik^^_Wpb(Hk9ErGZ%uL"
    "n7I@nV&*Cg6l*g9Jh{Bj+zDoE=00}*Wac5P>C6-4byt)L^e*!<674=^-e9&~nfIvKuAoe$7R2_+d<Qp~%+F*eU6mOM$Az>^>@fEZ"
    "WD4;PGl5rTreTN6lw#iTA~PGuad2iH9IZ1o9C0pFhgrbmOe}-?5t()Dze|~o>|lpX$fK|C%EZI6(l!&uq3!oV#qOogaw3P<J+m-m"
    "%iERZj!T!-l-iECm=#DJ|0&EGK|W_jWlbQ5guk<ZK!hC3g2KM*`7BHopQUE)Bis8Qvd(fScvdiuZqF>V+h60eFeK`ECF?!*>#Puz"
    "`&mFgceTh$A^WPiSz@k!&XSYE=z=ULOl8t6oUU1VvTM;ctD5@>%z@QwvMlJ=YO;V;6$WM7W2I=a-N<HgO?Gq6$1oex_>pt6+p`VA"
    "Y%Iy_F68xKT6Q;bYW+4FHCy&Xwk;(a<L;m(*=Psj?6cQ`58oymgw||z_CfN#V4r=IJeN$*en_sL4`n0jX=P(JWbU7rWq(F&?!fFA"
    "a_rGOJDEe*vNOom+$0<5b<T<G0u<=kCG5kaY>WX+i?eIV%|(|D)OY{e?5|AoF&i7YdTNdh>$Nt=7PwCivSzl<%<&-mgcCVXIOh0*"
    "v}Vo;VADS5fLG>FmxD4Or#IPl3d|V<qwRp4AP(coL9p)$+Z=>DbnTWimmGF<%)!XIAIrh`Vp3zyDh@!-*}?(HIhb8;eU<}0<NcR8"
    "5E$h^9NKnf&T;T_b55WGU7K@`>{!nn9QOy(a;}qS&h8u(VL8EMzo=~v*iZusa~@#r=R9QF2Isus*yA~G5W}%B=OfvbKgkIvyB<?="
    "5Eb10YYtp#rI|VLWH+mSP7*uaDhFVZu44|o7k6joVEfKN*7AkrIVIHE&pW4*?0(+PX@nbpMb1}pirA3bgo_5s#qc865oY^mb5Wr_"
    "Fy#io>-FDUG%~K1TsSe8t<LQMmXSJl2nCL;&7DBY2F}Z!O76W}a~F~AhW5FzyIT^LyB>kC)wxi)Z`ho>mz*Sfaxt=<*fsYY+4eb?"
    "dmTW)^IQz)N}J{0C6~i?xlhQpX-)16uE)uRbfIf~?%!<Nw_LC;a#1_F=jTR{!}=S!(Gc*o&gGMvDm@p8l>f<cVMB1kl8Y>cw-0l3"
    "af5S<$!_|h+;Vd0yeYSan*G}>*Gla&M&tq)OYD{VgXWvQ%k9YV<w3avHM{vs?hN8-oV+QyZksD_#@$<aE8w&OId&L%2ijmeP2Q2("
    "e;*)+$Id*xya!;O<MQ6fsahrPOTD~#atz<(aA)p5MLq~OVT2r`f^wl8gZ~Tf<Pd+zM{&1F4s!R41M<lfD7z$|iO^k<9AHSV2>AkX"
    "lJ}BB+bUmz{YZ{{gWucA*O1+8t$ZCdx5(reAIfpIT~o_9!*y|t97!v|7v*?R7Bcy6lr-UTL<+PolJBRcPX@@r8TcM6M>8nLp4{>e"
    "Ia<Q7)$)rt&*eZ;K567P$?oP{`5lhfC<nniK1KfU|L^D}IY)1hza#sJ;d0mrw3#iB!V~#Tp2$HIaufw}6zVfP<={2RVea#1lstz$"
    "8YYLLL9T$2Xo4J=ifor0=bpTf1$oL*OUYq?exXqgf<-f(yn+IM&5=WUDK}BGnOX8$OwR;zoO<#G*fwvMTiMb^`A@h|dny>Q-HQ~k"
    "u5Ecx0nlzmdj%RM@h=5#PRnhImh8%E1@Hp};;vj06m8(*Dpz!*`G=b*I+0829z|DjczagSorYO=Dq!Uj)=B}JSoJi;03yChF^B?="
    "zEccGj~uKB!bz(@aEq^E9Gl>*m`o0bdns@rZgEg>US7i$v)Q|Kih1O2h*T^g`?zxoJlBC26o_I@`A4yny<DY03*J?(IEu1Gfs3v<"
    "4LAAYiu0)H6<3&_mm-+mZlbu$QLGhz!qh8FfkAz5r2;eO;Y{(C9Me}SK5|I00#VKXu2;ZsylSZeZt`b4D1f~z{-H>w37uRNBJy3v"
    "SIFV^T%*vDeQS#Xgz)z36`+ni%~D`2KRZV8gPXu8Ay)n8ixM6gPgW>l6Sbm589-$IqHJxmPT8L9XPi-j5IiwXi4AQ{Yh{08rNfj#"
    "<bHpiauh2PDaSI|7v*H~xcNjmgGez*3D1OmO_je9?cJzElWD9~u4bYDC1OULot02nE78ixQk4hDq5g#O1i3bERGub#Qx7H1Ox`u+"
    "4YK`jt&-csW-Ec-DgPt~eU%bDqjrT7n3M7?byj;R-;qPtY$fR1w|*(VkWc<;CEAsx-pUAS9#XHw<q+;y#*yud&PqPJZmWcOUz>Ky"
    "6tbP0t(1_nV3sn6-2WP?RI(>>r3yavH<Sfz?SD$l1`e)L0?W~VRF+Zy^jk`xRZ2)!5=)h}aAG^ItOH*uOo>z1|EKaBwb<}Z3GIz0"
    "T-AitF93aQ;W8DP#gvIE%!;m+s^Cl2a)1hB_?tgfNW<=3t-{v$uZs%q386Kr_T*%|rRqj&OH)<-$>oTrY6!WEZK)bYZXV}V6KI&="
    "rD_svmoKPh!k_!KY8JWuP^jjSTh>Pv!p01PRN#;ok5yrb^|+y0L*9FSSAh)TcvQ88mETsua{@19Cw1O?M0J3IW;>}4l3N?4>L>^n"
    "S5+s;Jz;|C3<Vy!r#er5>XRyD02-vKi|p1*)n)RGyQjKBJ<0~Cu9E9M8`TYRi(ag{Ma@)iRlzi6bDRow&8SBzc$96(QT+*|XQ~P_"
    "zR&MePs!^oU-gXKXDw0vMXer;Q@x_VfYz$lG_HE2>JvFQ>{o@rrbERe=iv4#2(zoFs^ZD{h*rg?#r>|RFwIdVQwyh`s#N&cs8ngR"
    "xPLp9gta}W%4DbJt8&=7B`P@uT9>M@gTy7O^4P*eRX*Dur~(J+=xkLnwOHRnRRSSe6BW|Rr(IT+k>4Yes+>-`wo^5dbJ%3ncWAa>"
    "sD9!pR5w8-tVTJ~Dpc*wjV;wMzs^;w0jn&(s76faadij4G`{N2<ki|v-HZE?zIgrW0eEKBLzrQ(8k3RFW7UYM{8^<&j}~pOo=&a1"
    "cT%I-|1VKJpKRN;Q!n9uWGRL^YSb+!?yA>QpL@mX&1AbUQN0z`LVu}u&^X5x>Rpi3s`p@8HB5~xlJnElVDZfNP$PKYXsQ~gzuRo}"
    "89+-BY8;C@_Np(Do!VY~h3QACZ;<1-3Ux5KpBbUX46(}^^`rm49eBZNf2k4Maet}$EwF6$M{+I-Q-5I_H>*Q|dZ@#oSD2;-gylU*"
    "9mQ_<Q^!L|F<PC-^%`m+wLH91ok}C;by7p>q!x2$m0J4$uVqk6QFnDF%ND3}$m`ixwVe8g{7@^X>!DmVTIHK|Y7~B(oYau!tcy}3"
    "nYD`=b2K&Ps(F~T2>0Z<GXA-|)*J^T59-(}P4apHqs{A!Z_LA?D14PSmaX9DP3ArcJsJ(pTY!o`4~<;jQr6O(hf#ChYVHr~xKD2Y"
    "u{du#_hAQaP2N5>b!^^2?oY=+x!jp|iR}BH$V0c$V`|=g^4*+~_ZYoF-YX0Z^SCV4JT$ht;JhSqIcT2;>~hSiyman`$WWB$W#aG2"
    "dAY2ALY|8Ig&OXY$i(x=&C`*?Lccs{5_-<aD`VYi@+!$G)GiO=TN{2JK+HCK^Zp|b`Jp_dqGnq)K(@`dG_H7Enx?G5tntB`(7=(%"
    "|AVG2{9!chnB}_$aMJisnjWChX%Kzz%0V*_^_(V%iDES)sOg??%_O$uo(8pK?jjBFZ4G2!&aX8~Q9(7)tOOmYQnL|Lcg=202sJqD"
    "f4`(Th*hqE>cC%f7QmUC<|d3){?P=J-~3b!_E`;rEhAQFo{;CUQVnb?f;8{ozN7ib&h62B#?sYb*zoR)1`^-*cQpy*{g+&WOXPf6"
    "0|U-vqb8m8zN*RO-id-coHQzOaqOkhFxN_rmU`y3(jb3%lLqc0W{r*lY!7L0(C_irz-r;%4h;s`=lf|Y$#K*=4FX4QIcqSM%x|TE"
    "yX`2ZK|0P#od%MG;U_geSwd&64ZGM>YfDbC4O(Yr>Zo;tkEqrMZ%>Ot{9c9@Q`jlV+Kyy%XSKEqi_>Yl;#zBau}?p>NItK7r5%9A"
    "Jw!Vg{mepb5LZfQ$54;$a_v}*ezlX>-C5dcTsyA?%Vv78b`Iu~Teb7ZVR5N;AwnPj&?4foMHlTxa_UUl?c}DNrv07!?T5jL(83PU"
    "%|UyCCC}1cWk;uKK^4{p1AEqj8b0Mu?E`Xl9jJXq&i&SC@kHhv(Y|J#dTKwCQ&wl~-%Qn88%iFN`e<X}r(dH*S^mvWn}o}+O=f%4"
    "T7aFWPiV7%Vrz5A{()4Byz9E5S`{1}w0Z3BU@dZzKX_=1$UAhm)<CvXR%pwhId{=kvP&V_8uGsHu7wG$78U$oHd@4}1UA!tLvHbH"
    "E#?!7S^12d-S6ewp$n?ZcVvI=&xe)%l;`>0<RCETH^Wwu5A1nbV17%M-zGnRoSRqVgUFhCIUjX`cY1y&a%+gp??P^e*W`l(^PzWs"
    "Pij7AQ9eYv`3P&O4$ALG9=Dq3_oq!wmgU0*e9W5s#bh^ONk00|su%e?sp<2x`FokrkbjOmQb*)pWD8mT9ctmC%KuCbZO-L~LKe_D"
    "pEIe-7ctjg`Dj)QZ}XuMy4pJ*1kAh9`LL$;G31-bC-6i*TmYlo^MByG3+$jQC_uC6JFNhxv9rDaGs&e}3h-<#6BK}9BJwX7!9MpW"
    "m;&BUW5H~)7337mWvy2hARWE?je-Ld&`(%!n)*LFP;iyKDKEH9^l!5QIK8}FSnz?(^(YACK7<n$@Cy{=@m*S=;eKraLWOb*IN-TJ"
    "2bFe#f%||#z*v_8E2xA|3cj(o(!wSz^KGF6EX)gG2w83}bca_=p*Q!H09IX6*q-e!E9}C~Z7zhn?1)o^*cjJ$Dg>}~NmYm?`sw#V"
    "Kol|O3s;e2|L28kq5de`L2W~(7w#r%`K9m>-eb4Iqs(?$;Yl_+rV#qgpf!cp**V|BTWpZN@E)6}E_?(YXW>(>7c9hx^hIbPB(Z-K"
    "7h=L={agr;VvD{ok>zeKOs8h**M*of{`^v?B*#S_g=#h+xG<0PxmZ|CenGbi_3Z5GLKAy5w6G5Jt&@fDMvr(^2xwwnuOdg7y!|Xf"
    "YS3AiqSoZprEd|EmgXcCVVShaD1t{<N2el8DuS04!RLEWhay<{+<H*7l1b+jp_nmjDMGK3F}~;ou3{0AB}`#OnEKjCif)iY-{VEV"
    "y0;37a8EjHEP4TQ_JX3fOth^C1DXV3Q6zgGS`^J@tS%DZ>K3Ik^Y<cfk6Lvv%4hv+is0t{xTvTUv#6UzCN}VM5$e1vEsId+^*dB#"
    "MeVKAIpHqq5LI$?sScE{<1RX1axQPL!$NBDyADU#Z*6q#*-E{xBQ#>Vu86Rz)%7CVW}!L&xZyi=gP9^hH;P^K(xFc97_7tl?Cq+<"
    "%+<?PhokMoF&!vW@so6mxF27F+o4;@o?p_f!H%cfL{1sEbdZw`<LUO1gWnGw7*Bl~b>Pv|uh5+#njN5nJf-}pE|_fX)jEtYM<3Ju"
    "1y!K#E&KFT2TF+3EgiIV-*4*Tp(NGuu_Nlh<{p!&gUoL5Jsrd*awnY}Q8cbPz)gSU>hiHi_~>91wtS-wE7tj*&O~-YlsYRQ|9!ge"
    "ToR8CyT;;0#Td@T#1%WhnQTEZ$dgVE#Td=a8&r(qx1dR}H+dv|EXFW=<@jP~?~Z&bZVhC#sJH{J_4VS;kPR01V&}7q@hHyQR}39b"
    "Wp?pU_Gx}`5IGDt6ptszh#AF`$@b4{#k1JjPQ?q+nQbUuMo!9@Vidb;t`{S?sB&*Hu1<%k#c;40(X03%^kccjC&+%=;^MQ^w6Ci8"
    "I@#_s7T>^Lrz^%}<fBXRBXaNYU-1j@liL(S@Osas_#?T!omKn=%(0Ed31nMoS1g9YvRIDGSe!>rXDW)pbF^Jw4947Lb@4x(aIzSc"
    "ObGxtpAszXgI`MEMmy4@#EX@^D1lsV>y?tWxX>jX*oi$QP;-06mmm)G#kUgZw|rNWK*BxsW(gvD23bqMt?H3p0v*llsU^#}8EpwT"
    "AHhdTHZ$p#61=s^D@$;UKl`l&-2RWO<P00QrsO>N-VQ9eLeBO5O3*dcM3)4U%cangdjLOvD*;t7YIw<0Y+qkWfaW)`EkWBTyk5dd"
    "6sk*bj(-)D@Y&(`k|dbmOG{Fy)s?~$F|l&562$i`>rjG>qTAz2FuuRyTapJcXh|_^l$3xrH2KdGm?8NuEWs%qxvj)Pw!+6H-`L~|"
    "y*+#4r*~yVU-TgHt~jp8N!;wD9++#oRo{iJ`J#u+!7xJK53YLi^aCLY->M%<wmpXEM?&YU2l6U@rpLY(c3MB3oO5^S=a6%37yUdI"
    "a8wU>l4rl`7ZV-mpkGQJiZ=QcWcPlPekJ$CRn*6Gqkat#DXSh~%Z3knumgv_(r+X0F(G<TjV3PA15I-h==YOz`bzy_Oi*NcP-R-r"
    ")gPz64x9Ankyt!Xe-*1yj}u#ehdft%=^=kvlc-0i$rP&|^pOrn^&p_?!C`#or+-gQvtQ^xl2?-t`Vb~)(1)?zP4pN5AO1&=VfY~*"
    "eF7SL(hJEo=bj!auPJ<eCb_F5dKEb)PuJri+df}k!rtH1SCNy$9X-?%JHP8OdYqlD$0%6;3)jKlV8^X+g9}Xc4eqS8tpODI$jt^&"
    "&K`U<v?C{JkfAdsvl)hNT)vP21Ea+f!yvMs+Svd)-;faoK)uE&!)Wqc(8@5LY#)aiaKb&GVVFiv!Xg90CX~|+(8Z|>4X_N5b~7v|"
    "_c0d@2>nYRX~0xTx7o0fT3(Ab>>|6hZw-KkM=mfNWYzl($3Z7=Wq{r2`Ut~07X8ow4#9RO!&S07mu5hg!pNJ3JLDgmYXFEbXP*Iy"
    "3bFSMPpI8}mEk!JnK97tirQV<X?RP`2JJIMvGc192}sL0Xn?rn!#hI;Id@kWKsWl^*<d2)aRUvg1uJG5Fyru68o;*+@G0dUyHW)7"
    "-r<+Jlij4yQg5=`VOPreL6)K_Nk3cKo~U)NQV{X@!KI)Z?M*BlN}c!oDji1cyFM$ON6yPjOA%kRF1ZvVSY1`=ChG9RSh|DS2=105"
    "_NMx7DH34A-<O_bx!Te*<TkTgDdJiZUX%ip7+X~egn39&=?iL^`=k_xSG^CEVruy3j?yn+O%#^$$o=k)QkW2V`jtXW@j+FJYR>Ii"
    "DW7@gm5RvD`*JDr(L(+%Rg=r?52eNAw6k+*6%t3jm!fkB$}Rmy?)2UWyXciYjP~TXpw<Xd!22wtD~7MerZC=LZ)`yhGsH$vWf%Av"
    "IRw(d*q-dtdKi0<=ir{kUewg<ni1*=p4d2;ysn-z4o4?yFphvYVWe>swfTLR5kxeF&Ip(2>?_8JWczK6aXRd6x*BJavwDPa4h1GS"
    "8y6rS!({x8?8NhoV5d#`Xk1P1BkYYEkbL%!aSQU=8jNt%J{@I5fa|k=jr$>cmK&iPm||}Pb;*5)k&~dPji&)+h>f73EloGxrhr)!"
    "jQ40jlh($+$a}G?@g+6gKimj|l>JMLn4q;<VvHf@1DlL|SO7OO!n|qEPGc%={Cgwl=fCC}!Od#Z!k9z82y;ZMSvk#^kJ!W@BYfK)"
    "1{%xA@sQpKM7Lp{5$9IHUL%aSds>VZ>R=pb{7ONRlg97lyx@-UKV%XfH$pvmG!%PV3(dhY)W1u*l{rzHjag-`)W2#%nJ0}kI+j64"
    "!CPDwKpwV(%G%M;e^^;Zy!V4;U8r+tWEp5COYF*eP;>2#vOaX}1C<S-MMLJ51+h*0%hpoRZ-%npQ8B+PgM0HxV;N{RNiWJkVWfj)"
    "&&h3XWLYHno*Pz{$EHP;X~}u6rpyEb>9VgJr>X20N6jin&=b$0yan}gpI+XcJX{LP`+<5;J{;u8@{!acYee~Ya$elId=?N6QTb-p"
    "?PK{iFwM(x9J=o-hxJdJ@;}Md_^$j5wYe`XPo(AFT9+Hid)A(EEIAKTxrL_eZeD>L_XzI_i1D^%SNO6GUKLO(1vaT@PaTRXE4ovQ"
    "@y3dw?C$uA3Dj->{fg=EHm+E}R{B?<l<%Of*hscr?J6L~;E$`=4`x!uadNrVwE|?{GaV}+MbO@@0J{10Tm=fXT~8{2XnvVq0V6B>"
    "tO`Iumd6#b<mR1IA*Al7YAckmV@azhA;-UaRzOuX^h!k?I~7vt!i-BQ@dDG1RQh0yR8;BD4BsnZv=#cRvJ<NoR`vuPZc=4$X8W{q"
    "Ft*`QmB_m~GOKb7xnx&XPJ*<~wQ>eI1yxi6QCC_jmp}mMQVEBNeiJIO>qX^OZh;}xvdaDBvU_6XA#lwq0a5yXtAsP>!f}<5L9bR;"
    "qSP97x)NK#;~AAuj>Wa8#K~Y^S&1b)X+R}R`g?4vOeTj_!b%ZQyUCU4Qd)JY)R5E14V7io>|k|e1vQ`5yz*c2{y4D8j=ZN1uR_1Y"
    "mQ=MTH;1^YUew$tt!gSY@8?j3{>VP1Y6Z3ODymu!4p`MzaL}rd7~nI!>L~dqwywHB{o@u@!CGOxN7X&hTB{zC%gv=#(DU8iQ3V!x"
    "P-Rs#Ir|N(0u;JodX<XyRw}EC$#bW)svM%BOI4t99(qy5<z~I9cA>tOuxgA9JC|2O2=I7$b!+4r^sPoVqv&jPAi3rqt?o>%TlKE)"
    "3Axw2YRED*FRKAzZkt#gM7{QYs2&HM%!BI5L}Ol8&m!BlovIg;{p}ysOUU<aSoI2~?^(SLIQYft^_Z$vZ({G(RPSKY=heIZ|4CGF"
    "d{H%u{ZxMSDR}tzt_D}5DzO?+<fTv5!Q?P?0*s&S=fAGTxf0x|`UN>H<5$0>E-w#Pe<sh7k<}68^z~wOBDp@lTb;>;E>&a5E{m!z"
    "CdVv~Y7^!F+p8PNW0A4?E6XS{H6g#(RufF5KTS0`k)80k$&*@ik1zohAKqwc4joIr$)Dx*H?;#!WP&KaV1%hRW~0|kNOkYr$ux{S"
    "?@TtqzdS@>nobT!Bqqe3o}FewG??MJ2}kRQ(<Trr|CnOJoJQwkT1&nGtxcQ36f$ii*ZeZmF6Qymv=2ld(-CqXo^LwF{rx!W(8P2K"
    "=b7moQn3W4%dow8ZMs1$@}dd8xEr!e53#b|nVyov%Hbwh>|E_*`phB*nJ^kiJ86oc7QOvV0`A?LaI6kWF=fLc=d>x8)%<3HntZ<4"
    "1Y*?Hxu#MS@M}yMek!k<YRMz#u<1M5xo$QgFRj{IV@Gbk2h=!`SMJ^#H*%M~t3d}nBcrA{x!q|}6TlvBs%g#k*wg^BnlY~igFe^&"
    "HE2`|sHQ(Ts}|J23`Q`ZW*p<SshLLpx8BsiHpHh*%@PVsU0t)9TwYJE*+gywchu~nfTqTp^W<DSxCU?a!q*zmTtDoqc|+cJs%zeJ"
    "u^BZ2a=H4h1`pJlhc)Oz`#9EQ!#-6|qapuuOKRXr-;-B^F0Sv=8r<V|18W+&Ad8xR0Jl%7bs@*ajkRDuG+kBO5{P0gqUEJuYazhB"
    "?^oN4x^}%>i-5(&lWK=?e)F}6uRU$7MIOe`)LLv4`)<`PB=<KPYJs_TaI0O(?sTtROI~)fYqyYx-;r7n0;Vje#dz)L^;)=zrJb!k"
    "N)9gTYEP1f@_FqgNY27*(SK}QQVS~W&UdvS@}8Vr`-1E?YiluDKO0&59$5snpO{a1Ee{RnyIOFQ*Ob;qg9=%j01{*^$AhSa;Cixc"
    "Z6<J^XSH$`mshK1A2qeuA-~ku>hX{ss;wpGHYK%RftSpv{f~Tmt*t}duq(Q*IRyxp)U_n9g4uQLU^`wHNS;YvbqFZ=F{N$*t9em3"
    "ggg&UubW5<cYUs#K~2X^uY;_%^nTqc8Wu97ZVk1%_M~ndbsB%P4u(>XHFaC5!_`@JyU69n!a5jlO{}ZiPhQ`7bq8TGaJ>#`(N**6"
    "5Vy5{eI4?t)4l2tw^dqScLBItQr$JOJ6u#3Oicy4x;qrqv$F01IWF&2_mItOT8Hg)#Phm0)ME7XIuO+AKH=_OtqZYPR~Lo@p|~y*"
    "h*%w}Z2o~dBwR1<RhNtym{xTncCv3B%o8*=bu#KPCZ`TINn2XgLAsqjuMTOXQI2&8=d8n=v91LF2dk#865%FwFrllnP}>zh>%L-1"
    "4XXoA+viCg=*abu0tCg?!^qVpq8_4%MGNbFxa@%X7St@Gpxz%_Y-xR0a^Y>R2WxA@y?P9FuU6MXO1b%EJ-i1jck1EFb#qz$Y&>%H"
    "3*jC7s2(G+LkH`@$-OhHehb!pK|O-J#lO{~Y8vccf1H|bnNfd=4HnnK6XwpzdR(p5-Rm!t10Ao&lds~{2a}uVKs|uO`%CI!z&bLl"
    "9;Ch#&+0+v?>DsmHQ7ln)kDfVXiWWQ$iN%w0ZQFA*28evHM~9%(XwmmVK3@`u3k(n*Y~cM0^w8DXOf-Yl=@s&pIZ;P%#PCfg8%<="
    "fV6@E^`+z(_<KDtfVgw@sHJ{5)gw2%x~3k_7Co&0hdLxqtpATZjos?8VT439*ia{Hn+9yAr{**`u#oEwFf}>3uc0Y94iGmWrt<W*"
    "hGwjGQ3Fh68o*$k_qhR4N`Y+}I^eG7Heefhpltx{qv1{ic&yW78lbN#+S>qRV9Mf#A@J7f&@haeDmym>aZ}a?^ow0iG|VK&CC3`j"
    "$)vn#SOV4N!G@KvdP!=4*@<sm1N>xaS2O@Kxl_`BlK$p~2IReL_|b5VJa6@Cz+50Crr{>}kF9FBMNJQMZFoq{YZf)UBHQyX8$M9e"
    "l{O7ukcWD%0SdA(RRiEK#jl2Vn%LoELox-fY1V)ySva_%iUL~aH+&<<xbOyCiLB?1_F$G~H#TKGavDK#iQM1ViUPX$G<KxcqlY#^"
    ";y&wI<4{=7`Za>IEgjQ{;yP+p<8m5tqN;HP{E}WaVt$|cx^WlTP7P>8^_bkD5gsieQySq)I3}tQ!#itfBUF+_RgG6!xpyNbKta<Q"
    "ZzB&huJI3Qv7%Gs3tAV@s}aNF;HHfqfk^z(_yxG3p)rJ<>{~WQQTxdw8<P;qqH9d25jk5LmDC}$M`IDk3U1Vc>AJ14jLY<FG_kD3"
    "jg1h(PHy~%{2xU&;)a)cn4K_#I%9UBJ}E2A2;rVI+U!9t<1d=gihZjxqc;0mXa*?%{GQp5nmv7C_J=%ny}1oWN=kD(C<^{Ccf_96"
    "$J~Y5tp0B9K@KtF%{V)hW#&Q5dfz;pTnajx;UM-p%M6p!f<MiuD~iXNF>u!k%osP%@-ok2%^sN-a38>HE?R9yg6U(4c?q@aHPnnF"
    "_xy4*y4i#cW|SKjrkWA86cBEPI<ZV?-cHV^51MyF9a3V(j{Wx`^I>w(JU3%n^xa@SL-sMQ=5ypYtDpHHdHi<Q4C1$_$o%^MujT`}"
    "ZX9IBs(3ZS96`2;Hs%<1eUn*;{;kZ6!AN|OIgRY1o|~~9ZNF_+kmvZ{&1&jxNHFJ-x8;=?I==iH<`NuId1fPd9*#6uP_qe}%=J*w"
    "yO?1vt$S|<etpMeX+q;wwH8KQctbHpOIqV;ffq`X8x{v@mms!)=vDvJ;tZp$i57SASlh>f*6^K=#RKJ84~q}EoZfGN;cIP~#TRU7"
    "iyt*#5Nh$Ktv~Kq0%*iGv!x^1hu^V4ZXgS>bYtPoEj^$)*lQU;E$3Xa0HgnsZ5c|<CBYUnkI|1TBWcRXrk2rwT_0G+AOLEbWgIk}"
    "E*9)|bL5s82#yW10MxX3WtmF>^#PXoPy~is0Bw4gS=Q4+eXwN{*|OCZ9GAf@Ex7DsmRb(6qaK#i^kiv?1xCLUXIidN7sW^mj7Szf"
    "vpk^gxA+#AHSQf`c?Lg{1(uiOu==p&4Ngvj1=czPd6qBa{_=<g`kkBSE%9Kc7g^vlEgo$Vk>{4hmUOc7yl#<_`@U=oy2cAiOBRxF"
    "A6vk2dN$mm!tC|4MQ!ukl27g~&KBgef3>xMx~8tQ7-;;bZI*Hh2rRKwQLlbHi-iIXsVq1qLi<@j3u`!M`9<AEBWM=e^nNR>EdLs9"
    "bs$gq1FJKP9NJsms9A?KRuATN$LdWhP9L_mq)9estbSC|HOmS^&cofU*aytz)?ws3>xvcEb@OE_^4Me6TTv;dPPA^LmX+_UJIKAO"
    "(YlBHmLIn6qZU2yT0vEvHO6`p(Lj5xNHaT_V7*4O?*>|LL&y5S`UkaqJ-~|Td)#L0YqGVhv;wcXxyA|zFu}+AH?@c^v+^h~$-^2+"
    "{=UtufCFC_T9Foee!3Onx$y2*A-Vk~wkBih`O6A%(Ujd*3ArveT2V;eaj;6s(J;-Ljm+f_RyAGR#j^s>vP`n-$*p@=tAV;55?HZu"
    "%ucpeQR|2#D~=5(xfN?WeuEVWP1pXmenm7p&-#rXYYMF2sn4lR)_=)0xx4j08X<pV{ege~nDrO;d%xP?W`%xrAm8Wzesw1MW`18i"
    "=*ghAUt7X0e*ag0T5F8|8bAT-ZhS>{_?cDz1KHHiHv"
)

PERM = (0, 9, 8, 7, 6, 5, 4, 3, 2, 1)


def u_verts(i, j):
    return ((2 * i, 2 * j), (2 * i + 1, 2 * j), (2 * i, 2 * j + 1))


def d_verts(i, j):
    return ((2 * i + 1, 2 * j), (2 * i + 2, 2 * j), (2 * i + 2, 2 * j - 1))


def hex_star(i, j):
    return [("u", i, j), ("d", i, j), ("u", i + 1, j),
            ("d", i, j + 1), ("u", i, j + 1), ("d", i - 1, j + 1)]


def verify_tiling_and_geometry():
    """Verify exact determinant-8 edge-disjoint 4-hexagon rhombus tiling and reflection symmetry."""
    h00, h10, h01, h11 = hex_star(0, 0), hex_star(1, 0), hex_star(0, 1), hex_star(1, 1)
    tris = sorted(set(h00 + h10 + h01 + h11))
    ups = [(i, j) for k, i, j in tris if k == "u"]
    dns = [(i, j) for k, i, j in tris if k == "d"]
    assert len(ups) == 8 and len(dns) == 8
    # Sublattice Lambda = Z(8, 0) + Z(5, 1) has det = 8 and kernel (i - 5j) mod 8 == 0.
    assert (8 - 5 * 0) % 8 == 0 and (5 - 5 * 1) % 8 == 0
    assert (8 * 1 - 0 * 5) == 8
    assert sorted((i - 5 * j) % 8 for i, j in ups) == list(range(8))
    assert sorted((i - 5 * j) % 8 for i, j in dns) == list(range(8))
    vcnt = defaultdict(int)
    for k, i, j in tris:
        for v in (u_verts(i, j) if k == "u" else d_verts(i, j)):
            vcnt[v] += 1
    assert sum(1 for c in vcnt.values() if c == 1) == 10
    assert sum(1 for c in vcnt.values() if c == 2) == 19
    assert all(c in (1, 2) for c in vcnt.values())
    bverts = [(0, 0), (2, -1), (4, -1), (5, 0), (5, 2),
              (4, 4), (2, 5), (0, 5), (-1, 4), (-1, 2)]
    assert {v for v, c in vcnt.items() if c == 1} == set(bverts)
    for idx in range(10):
        a, b, c = bverts[idx], bverts[(idx + 1) % 10], bverts[(idx + 2) % 10]
        cross = (b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0])
        assert cross > 0, f"non-convex turn at {b}: {cross}"
    # Verify reflection symmetry (x, y) -> (y, x) preserves both u- and d-triangles
    # and induces PERM = (0,9,8,7,6,5,4,3,2,1) on bverts.
    def refl(v):
        return (v[1], v[0])
    assert {frozenset(refl(v) for v in u_verts(i, j)) for i, j in ups} == {frozenset(u_verts(i, j)) for i, j in ups}
    assert {frozenset(refl(v) for v in d_verts(i, j)) for i, j in dns} == {frozenset(d_verts(i, j)) for i, j in dns}
    assert tuple(bverts.index(refl(v)) for v in bverts) == PERM
    return h00, h10, h01, h11, bverts


def f_crit(t, s):
    p123 = (s ** 3) * (3 * t ** 2 - 2 * t ** 3)
    p1_2_3 = (
        (1 - s) ** 3
        + 3 * s * (1 - s) ** 2
        + 3 * (s ** 2) * (1 - s) * (1 - t) * (1 - t ** 2)
        + (s ** 3) * ((1 - t) ** 3)
    )
    return p123 - p1_2_3


def verify_critical_bracket(t, s, sign):
    assert 0 < t < 1 and 0 < s < 1
    c0 = Fraction(-1)
    c1 = Fraction(-1)
    c2 = -(1 - t) * (1 - t ** 2)
    c3 = (3 * t ** 2 - 2 * t ** 3) - (1 - t) ** 3
    assert c0 <= c1 < c2 < c3
    assert f_crit(t, Fraction(0)) < 0 < f_crit(t, Fraction(1))
    val = f_crit(t, s)
    assert val < 0 if sign < 0 else val > 0


def canon(labels):
    mp = {}
    out = []
    nxt = 0
    for x in labels:
        if x not in mp:
            mp[x] = nxt
            nxt += 1
        out.append(mp[x])
    return tuple(out)


def gen_nc(n):
    res = []
    def bt(i, nxt, stack, cur):
        if i == n:
            res.append(tuple(cur))
            return
        cur.append(nxt)
        stack.append(nxt)
        bt(i + 1, nxt + 1, stack, cur)
        stack.pop()
        cur.pop()
        for pos in range(len(stack) - 1, -1, -1):
            c = stack[pos]
            saved = stack[pos + 1:]
            del stack[pos + 1:]
            cur.append(c)
            bt(i + 1, nxt, stack, cur)
            cur.pop()
            stack.extend(saved)
    bt(0, 0, [], [])
    return res


def build_quotient_hasse(nc):
    nc_idx = {p: i for i, p in enumerate(nc)}
    nc_set = set(nc)
    m = len(nc)
    orb_of = [-1] * m
    orbs = []
    for i, p in enumerate(nc):
        if orb_of[i] != -1:
            continue
        j = nc_idx[canon([p[PERM[x]] for x in range(10)])]
        oid = len(orbs)
        if i == j:
            orbs.append((i,))
            orb_of[i] = oid
        else:
            orbs.append((i, j))
            orb_of[i] = oid
            orb_of[j] = oid
    q_edges = set()
    for oid, members in enumerate(orbs):
        p = nc[members[0]]
        k = max(p) + 1
        for a in range(k):
            for b in range(a + 1, k):
                q = canon([a if c == b else c for c in p])
                if q in nc_set:
                    q_edges.add((oid, orb_of[nc_idx[q]]))
    q_edges = sorted(q_edges)
    hat0 = orb_of[nc_idx[(0, 1, 2, 3, 4, 5, 6, 7, 8, 9)]]
    assert len(orbs[hat0]) == 1
    return nc_idx, orbs, orb_of, q_edges, hat0


PI3 = ((0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 1, 2))
PTYPE = (0, 1, 1, 1, 2)


def precomp_region(tris, bnd_list):
    vset = sorted({v for k, i, j in tris for v in (u_verts(i, j) if k == "u" else d_verts(i, j))})
    vid = {v: i for i, v in enumerate(vset)}
    tb = [tuple(vid[v] for v in (u_verts(i, j) if k == "u" else d_verts(i, j))) for k, i, j in tris]
    kinds = [0 if k == "u" else 1 for k, i, j in tris]
    b_ids = [vid[v] for v in bnd_list]
    bset = set(b_ids)
    keep_sets = [bset | {x for tj in range(ti + 1, len(tb)) for x in tb[tj]} for ti in range(len(tb))]
    dp = {(tuple((v, i) for i, v in enumerate(sorted(bset))), (0, 0, 0, 0, 0, 0)): 1}
    for ti, vs in enumerate(tb):
        keep = keep_sets[ti]
        kd = kinds[ti]
        ndp = defaultdict(int)
        for (st, cnt), mult in dp.items():
            sm0 = dict(st)
            nxt = (max(sm0.values()) + 1) if sm0 else 0
            for v in vs:
                if v not in sm0:
                    sm0[v] = nxt
                    nxt += 1
            for pidx in range(5):
                pt = PI3[pidx]
                sm = dict(sm0)
                def unite(a, b):
                    la, lb = sm[a], sm[b]
                    if la != lb:
                        lo, hi = (la, lb) if la < lb else (lb, la)
                        for x in sm:
                            if sm[x] == hi:
                                sm[x] = lo
                if pt[0] == pt[1]:
                    unite(vs[0], vs[1])
                if pt[1] == pt[2]:
                    unite(vs[1], vs[2])
                if pt[0] == pt[2]:
                    unite(vs[0], vs[2])
                items = [(x, sm[x]) for x in sorted(sm) if x in keep]
                mp = {}
                nl = 0
                out = []
                for x, l in items:
                    if l not in mp:
                        mp[l] = nl
                        nl += 1
                    out.append((x, mp[l]))
                ci = (0 if kd == 0 else 3) + PTYPE[pidx]
                ndp[(tuple(out), cnt[:ci] + (cnt[ci] + 1,) + cnt[ci + 1:])] += mult
        dp = ndp
    res = defaultdict(lambda: defaultdict(int))
    for (st, cnt), mult in dp.items():
        sm = dict(st)
        res[cnt][canon([sm[b] for b in b_ids])] += mult
    return dict(res)


def eval_region_int(reg, u_p, d_p):
    out = defaultdict(int)
    for c, pd in reg.items():
        w = (
            (u_p[0] ** c[0]) * (u_p[1] ** c[1]) * (u_p[2] ** c[2])
            * (d_p[0] ** c[3]) * (d_p[1] ** c[4]) * (d_p[2] ** c[5])
        )
        for p, mult in pd.items():
            out[p] += w * mult
    return out


def glue_two_int(vA, bA, vB, bB, keep_bnd):
    all_v = sorted(set(bA) | set(bB))
    vid = {v: i for i, v in enumerate(all_v)}
    a2 = [vid[v] for v in bA]
    b2 = [vid[v] for v in bB]
    ki = [vid[v] for v in keep_bnd]
    na = len(all_v)
    out = defaultdict(int)
    for pa, wa in vA.items():
        if not wa:
            continue
        ea = [(a2[x], a2[y]) for x in range(len(pa)) for y in range(x + 1, len(pa)) if pa[x] == pa[y]]
        for pb, wb in vB.items():
            if not wb:
                continue
            par = list(range(na))
            for x, y in ea:
                rx, ry = x, y
                while par[rx] != rx:
                    rx = par[rx]
                while par[ry] != ry:
                    ry = par[ry]
                if rx != ry:
                    par[ry] = rx
            for x in range(len(pb)):
                for y in range(x + 1, len(pb)):
                    if pb[x] == pb[y]:
                        rx, ry = b2[x], b2[y]
                        while par[rx] != rx:
                            rx = par[rx]
                        while par[ry] != ry:
                            ry = par[ry]
                        if rx != ry:
                            par[ry] = rx
            res = []
            for x in ki:
                while par[x] != x:
                    x = par[x]
                res.append(x)
            out[canon(res)] += wa * wb
    return out


def delta_int(p):
    a, b = p.numerator, p.denominator
    return (3 * a * a * b - 2 * a ** 3, a * (b - a) ** 2, (b - a) ** 3), b ** 3


def y_int(s):
    a, b = s.numerator, s.denominator
    return (a ** 3, a * a * (b - a), (b - a) ** 3 + 3 * a * (b - a) ** 2), b ** 3


def verify_ineq_flow(b85_str, q_edges, n_orb, hat0, v_lo_int, Q_lo, v_hi_int, Q_hi):
    raw = zlib.decompress(base64.b85decode(b85_str.encode("ascii")))
    pos = 0
    outflow = [0] * n_orb
    nnz = 0
    n_edges = len(q_edges)
    while pos < len(raw):
        eid = int.from_bytes(raw[pos:pos + 2], "big")
        ln = raw[pos + 2]
        pos += 3
        assert 0 <= eid < n_edges and ln > 0 and pos + ln <= len(raw)
        val = int.from_bytes(raw[pos:pos + ln], "big")
        pos += ln
        assert val > 0
        u, v = q_edges[eid]
        outflow[u] += val
        outflow[v] -= val
        nnz += 1
    assert pos == len(raw)
    Q = Q_lo * Q_hi
    for i in range(n_orb):
        if i == hat0:
            continue
        assert outflow[i] * Q >= FLOW_SCALE * (v_lo_int[i] * Q_hi - v_hi_int[i] * Q_lo), f"Inequality failed at orbit {i}"
    return nnz


def main():
    h00, h10, h01, h11, bverts = verify_tiling_and_geometry()
    verify_critical_bracket(T_LO, S_LO, -1)
    verify_critical_bracket(T_HI, S_HI, +1)

    nc10 = gen_nc(10)
    assert len(nc10) == 16796
    nc_idx, orbs, orb_of, q_edges, hat0 = build_quotient_hasse(nc10)
    n_orb = len(orbs)
    assert n_orb == 8524

    p0 = h00
    p1 = [t for t in h10 if t not in set(h00)]
    s1 = set(p0) | set(p1)
    p2 = [t for t in h11 if t not in s1]
    s2 = s1 | set(p2)
    p3 = [t for t in h01 if t not in s2]
    def vset_of(tris):
        return {v for k, i, j in tris for v in (u_verts(i, j) if k == "u" else d_verts(i, j))}
    v0, v1, v2, v3 = vset_of(p0), vset_of(p1), vset_of(p2), vset_of(p3)
    bset = set(bverts)
    b0 = sorted(v0 & (bset | v1 | v2 | v3))
    b1 = sorted(v1 & (bset | v0 | v2 | v3))
    k01 = sorted((set(b0) | set(b1)) & (bset | v2 | v3))
    b2 = sorted(v2 & (bset | v0 | v1 | v3))
    k012 = sorted((set(k01) | set(b2)) & (bset | v3))
    b3 = sorted(v3 & (bset | v0 | v1 | v2))
    r0 = precomp_region(p0, b0)
    r1 = precomp_region(p1, b1)
    r2 = precomp_region(p2, b2)
    r3 = precomp_region(p3, b3)

    def eval_orb(u_p, d_p, Q_expected):
        c01 = glue_two_int(eval_region_int(r0, u_p, d_p), b0, eval_region_int(r1, u_p, d_p), b1, k01)
        c012 = glue_two_int(c01, k01, eval_region_int(r2, u_p, d_p), b2, k012)
        full = glue_two_int(c012, k012, eval_region_int(r3, u_p, d_p), b3, bverts)
        assert sum(full.values()) == Q_expected
        assert all(w >= 0 for w in full.values())
        out = [0] * n_orb
        for p, w in full.items():
            # Verify exact reflection symmetry before summing over orbit!
            assert full[canon([p[PERM[x]] for x in range(10)])] == w
            out[orb_of[nc_idx[p]]] += w
        assert sum(out) == Q_expected
        return out

    # Lower bound: P_kag(P_LO) <= P_M1(T_LO, S_LO) <= P_M1(T_LO, s_c(T_LO))
    dp_lo, q_dp_lo = delta_int(P_LO)
    up_mlo, q_up_mlo = y_int(S_LO)
    dp_mlo, q_dp_mlo = delta_int(T_LO)
    Q_k_lo = q_dp_lo ** 16
    Q_m_lo = (q_up_mlo ** 8) * (q_dp_mlo ** 8)
    pk_lo = eval_orb(dp_lo, dp_lo, Q_k_lo)
    pm_lo = eval_orb(up_mlo, dp_mlo, Q_m_lo)
    nnz_lo = verify_ineq_flow(FLOW_LO_B85, q_edges, n_orb, hat0, pk_lo, Q_k_lo, pm_lo, Q_m_lo)

    # Upper bound: P_M1(T_HI, s_c(T_HI)) <= P_M1(T_HI, S_HI) <= P_kag(P_HI)
    dp_hi, q_dp_hi = delta_int(P_HI)
    up_mhi, q_up_mhi = y_int(S_HI)
    dp_mhi, q_dp_mhi = delta_int(T_HI)
    Q_k_hi = q_dp_hi ** 16
    Q_m_hi = (q_up_mhi ** 8) * (q_dp_mhi ** 8)
    pm_hi = eval_orb(up_mhi, dp_mhi, Q_m_hi)
    pk_hi = eval_orb(dp_hi, dp_hi, Q_k_hi)
    nnz_hi = verify_ineq_flow(FLOW_HI_B85, q_edges, n_orb, hat0, pm_hi, Q_m_hi, pk_hi, Q_k_hi)

    assert P_LO > Fraction("1483/2838")
    assert P_HI < Fraction("6688/12703")
    assert P_LO < P_HI

    print("Verified det=8 edge-disjoint 4-hexagon rhombus tiling (8 up + 8 down, 10 boundary, 19 interior).")
    print(f"Verified lower bound: P_kag({P_LO}) <= P_M1({T_LO}, {S_LO}) (nnz={nnz_lo} NC_10/G2 flow edges, F<0).")
    print(f"Verified upper bound: P_M1({T_HI}, {S_HI}) <= P_kag({P_HI}) (nnz={nnz_hi} NC_10/G2 flow edges, F>0).")
    print(json.dumps({"interval": [f"{P_LO.numerator}/{P_LO.denominator}", f"{P_HI.numerator}/{P_HI.denominator}"]}))


if __name__ == "__main__":
    main()

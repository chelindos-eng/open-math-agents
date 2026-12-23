#!/usr/bin/env python3
"""Exact rational substitution-method certificate for the kagome bond percolation threshold.

Proves the rigorous two-sided enclosure
    26139/50000 <= p_c^bond(K) <= 52611/100000
    (0.52278000... <= p_c^bond(K) <= 0.52611000...),
strictly improving both endpoints of Wierman (2017) (0.522551 < p_c < 0.526490),
chelindos-eng-1 (1483/2838 <= p_c <= 6688/12703), and
chelindos-eng-2 (2613/5000 <= p_c <= 329/625).

Method:
  1. Decompose the kagome lattice K into edge-disjoint translates of the 16-triangle
     (4-hexagon rhombus) cluster R = H(0,0) U H(1,0) U H(0,1) U H(1,1) along the
     determinant-8 sublattice Lambda = Z(8,0) + Z(5,1). Each tile has 8 up-triangles,
     8 down-triangles, 10 outer boundary vertices in strictly convex CCW order, and
     19 interior vertices, with reflection symmetry perm = (0,9,8,7,6,5,4,3,2,1)
     preserving both up- and down-triangles.
  2. Compare independent bond percolation on K at probability p with the exactly critical
     planar wheeled Martini lattice M_W(t, r, s), obtained by replacing every up-triangle
     by a Y-star of edge probability s and every down-triangle by the 4-vertex, 6-edge
     planar wheel graph W_3(t, r) (an outer triangle of edge probability t plus a central
     vertex connected to all three corners by edges of probability r). Each 3-terminal
     unit cell C = W_3(t, r) + 3 legs(s) tiles the up-triangles of the triangular lattice;
     by Ziff (2006), Scullard (2006), Chayes-Lei (2006), and Bollobas-Riordan (2010),
     M_W(t, r, s) is exactly critical when F(t, r, s) = P_C(123) - P_C(1|2|3) = 0.
     W_3(t, r)'s exact 3-terminal probabilities are cross-checked by brute-force enumeration
     over all 2^6 = 64 edge configurations, and strict monotonicity of F(t, r, s) in s on
     (0, 1] is certified via Bernstein coefficients.
  3. Compute the exact integer-scaled boundary-partition distributions over NC_10 (16,796
     non-crossing partitions) via sequential glued dynamic programming (zero floating point),
     verify exact reflection symmetry P(perm(pi)) == P(pi), and sum each distribution over
     the 8,524 orbits of G = {id, perm} on NC_10.
  4. Verify the embedded sparse non-negative exact integer flow f >= 0 on the directed
     cover edges (O_1 <| O_2) of the quotient Hasse diagram satisfying
         sum_{O': O <| O'} f_{O,O'} - sum_{O'': O'' <| O} f_{O'',O} >= D * (P_lo(O) - P_hi(O))
     for every orbit O != O_0 (where O_0 = {(0,1,...,9)} is the singleton bottom orbit).
     Because perm is an order automorphism of NC_10, every orbit edge (O_1, O_2) is biregular;
     spreading f_{O_1,O_2} / (D * |E(O_1,O_2)|) uniformly across E(O_1,O_2) gives a
     non-negative flow on NC_10 certifying P_lo <= P_hi in the stochastic order on Pi_10.

Pure Python 3.12 stdlib only; zero floating-point arithmetic is used during verification.
"""
import base64
import itertools
import json
import zlib
from collections import defaultdict
from fractions import Fraction

P_LO = Fraction("26139/50000")
T_LO = Fraction("2/5")
R_LO = Fraction("62/125")
S_LO = Fraction("403919/500000")

P_HI = Fraction("52611/100000")
T_HI = Fraction("2/5")
R_HI = Fraction("1/2")
S_HI = Fraction("806419/1000000")

FLOW_SCALE = 1000000000

FLOW_LO_B85 = (
    "c-j<PcVHC77ryuH-d^3?>nWF9&E4ff8VLyrkdO-rX+Y?`BORnk69g&JJJLZx6jZt(O#uO=DX3HhL7Ia46A=Ls1b;7o?A?~x*_qjy"
    "SHAbXRmBPPV`Ei368foJ5MxvcF#V!Rq**Et5?-jhh(Dt8LH<$YhhdW{0Q6J^$)^fYxhhP#s$}4ZDvj)_OyGa2EGkjuQmU!|<GiXu"
    "nDSH&;aH$*1mRCr3014g$fhc%ZK?{=sVd2<Y68-$nu5Bino)|Xn&MS0Kmk=Nen3ZP&Z)XXP^o&rI8*f!sG+JijaKy`qpB|ns(zr;"
    "s{Wu>szGE{4dI6l<-3OQ)e+QOH34{6H68kksu@t9QOyLsq?!#{shUIoQ!Rm{QZ1(h)hfv6RjVNlQLO>hQoTi;RcoPdqgn?cs(Ob$"
    "Qf+{`o$7s>pxO#iQf&uTsCGa%QuPspGSyDtplTOi+=KWJRC}Rcq}m5{scJu@CaO<>_f(%!1JwcgNp+C=tByevQk{h39n~plzEOP%"
    "ajxns2)k8Z!=A4C2I5H7C18;1djUOuQe8&<TdFI_Jfr#n@wuvN(0s1CfwG|LCMx@?Zo%DC^%I15RKEeuRR62_`5lHAsy`6(Om!cY"
    "i>f~%>{C5}zMJYHV#2ED0&V|U^#b3HQT+$o22#O)g$PAH0$e|kfU18;M0!6`W2%iL^xjAsG;2s&WNaoKjN?d;G$I4&At@01lbKeN"
    "1$3TlP(CF)ltJVGoa6-Eq*xeUB_9?aCO<yhMgd&^g_59rNI}G}p%5-6Qdl5kT}l?{)iD%7!grJc{VA#i!+uJI&P!<^C#AzWm@;74"
    "Ntw`nPPL&X%AyY_8x*8EP^u{hQhmy$2b51HD#W2D)DX0WieN0IC}=7bLtBR$(IzV4Vx_c<8dEBj5vY=jwSs0ewdJ=;9iYjl&U~p4"
    "AW%O9a%doE3k`xUnFfQl(nuKE(I|fJG@6FfSTy{NUIq1~akPrYgIdyS5Vz0-uJsLwJ!l$)Lo^*?cbWmQ7tMmH3-JUbngeQ0b0NM="
    "^8pVnfO;}5gm9P^Q4d;%m_KPbj0<Tc46A7sggx{&Bp<Ei6-4V{+)D349Y-5syhB@1)t<KE<2c%em&<88I(DTUaQ#UiA^UUMDUfzL"
    "?ZO*l=wlcz&~6yCv<JF0+6ysC`(XT$K0!h|`V{gyIshS`4nmtihY-7)K11w9It(au1Y&#o0u-V1FdU%oApJ|<1Ka2_kHZyy8#jS5"
    "bO*{;^egZw{RaPLx<}{e4^TDzNk;k$w2vOuyh~oOaMb)bX$@j{i{+^m$1^Yiu)#}b;RDZ|B(5pM^DROfP>Wv_(y1FVxVxF4HmFUf"
    "!0&$=3cx)n<l${d<50|k1m%Dkm7uGrf^`9^A>Ksuno=#O94+}Bw1!j<W9bUUfmgr;ZXsSLBj)m?na9&^K5q-SvW48FC0yTXeq(R("
    "ide_%<2~-<`}7q);Ho|W9mOFioADWp6YzP>Bff$85Y9qdfOA~`Ri5tGc;5U-?Qs)22W~-d;3qgOxJw`67apBoVH|+pAUwo9UKS7d"
    "k^hj4|Hve$NG<Tx71T6KkU)}Ppf!S#QUw#}55WTU62S)Ta3K~_2O$pVD0ras5K>^8Dx?C>g*1LYLORV5>OdSX<Nyzay7Z$^57q%f"
    "1DF>I1(4E&Lh2^)I(aHY`8maq-V;h-?;uo>L1;=4I?}H~Cu%HorbMA9Ph6oFq~$_ysNWL$0fUA9bVC?Gy@WwjCX9u-r!WrcurMCN"
    "*TQSmRG3T=VG1<Yg*T8|E=+@Zx-gx#3$tj6FdN3}!d#es6Xw%nVF7HP3CkcT!g4wzte~i{k{kjH<z@m4<-@|;pwESOAe9O0fs?|!"
    "px1>DxTejZ4Z<$OtQ9_nWwEdurhu>q7%%Jv`V0FhD0~W>77hUOg@Y`VgwLQoARLD9mv97@d%{r|2MeD=w?;Sx>1*Lj;5Xr`n##{|"
    "<>#UI2p4Of@Ez2@2-nf<lyC#WN#Q2cM}%ASuJ9W_;D5aR4qZoq=lUJtK4=av(x$=#s1NdMMN8p1#!L`ipuCUp9|E6?DyR>M1YM#C"
    "h*nWV%q>x(Vo?LpC29e!s6*LC(E!I1(FnP%D6?=DP4L_o6$rgVGc0RF3$Rp-!=j;LJZvSR3)mzkK>dN3NM}ShD?8DHj5DGaHlOH+"
    "a6k-@P7KmTu@*VS3@C%eOkTrcZPuq^7OfQXV6lnyAe<KKQ&?;O>Laq^ZY%PNsuD{u<dj$nW4YKE;$5)}+GAol#K~d>NGn!Cw@|EN"
    "X(zHC?<Y2;dSWxOh}Dpeh|O7HiY;h{*pljtZD^#}4*DJ}N*;+Fp}#J6hImr!0(rUE72$JYH`tzu-D{rM1DGN9<YK+ZCcZ=(u{XUh"
    "vQTaz_9a>DM|KvRiQ-7m0dXQhoK9`TSx~PP=W{QY@Cd8`?ujcQ))LnM9mKcEC%!`o;(EUPE)|Ka&?kuR)5qc_x-Ie)IwWob+K4-#"
    "UMcS4wI+Vdf<)X+OT|6(Kk*Z2&WfKx{8u~(u|zxswO#y-SG#zW1&R0tG?&Cv;CJ~Ygmm#Mpt*P&x{cx)Ko-9N_K9a<(Te9_e=MGd"
    "#voqgR$PK{mdLXzR{WmsikDehiC5s7CjJ1kR=f(V5q}b>eRJ_=UP<B|Xm5$XumBZ*g}uLc5B00WKM?&<ypQ@*#6MXSh!0@ZiGRV6"
    "Ek1-KijU~9_?Y^OPoQrqKBeg_N+!6~BHAUZ)tLNHEeT|KNv(zTvRcRG)p}5Z+CYA_5&j`+8J1IO69h@EP(QVWwUpXQ>(mY|6T`Yv"
    "9SeG*jt4bT`$?~k0OQmt5EiLx0aw)-6jIkAi#iv&w(7c||I~S))#@mu6m=t(wdxYOqb{wvxiO1;bs3Sm8O(+1YUrP;TS9zE-3l~C"
    "-4<$>x(n4)cSXdh?uJHr>hAD=q3#JOSKSM8y85M>vb|}8x(}#C-51tB)cs)iUd`5EYxMwNpn42&UHt|@Jp;ycHS66B^<q9+LjBcC"
    "Nm9Sdjo(V~>TM*b_tFyeJ}OnS6d$Pmg8o$>qvPr;5MNi{0CLs0NT<FFTBZI4!btV65Z0;haSeaaVD+D*s99c1TAnhJ!naFS2!kXW"
    "@Vk@*S|O#7PhvafzLddcs+0+_o>Uv!9H|aXk#cy;1$m{q<dE_xS1P5YQWKs+QWv@?b*DF_9-xlWOLRoy*<T{{gVb8;5790S09}#>"
    "!gW^~L|3H2bX<BFbW9oo8X^s44JeIZJ69S>r=`)<PkNPNq;Zrbji)qe0-cg3LDxi@!WOqQjXFs)Ky{==z=zUOx-Bi|CcFb~4@=sO"
    "(gt9dw2@9o9|FHf+j$J6k3gcdoA29871F+%dq1f;a}*SoKBq>~2~eDLk_X}xS)?ziS~|@Zl5~dZOBbR2R^qAuq4XW(|D^9>cqCnh"
    "6eIlrV{hpy)SpY&YTEuIb&;-vnoBoec~80tO-Jcg&Eb6*&uSF<PGbfs8lIT7G*+6evC+#KJ6+VURnboqLl%t}f>+~%dW^<TZ)yTC"
    "bkQV1(rJQZ(uC-dCYdxEo`Sz?$|y$DiVapx8x{hZVK8;j42MOn8Oh62Gm4idTZVTvQy`>irlIRt&2%=oH8Wr;(9GdwqnS&GHS?&y"
    "W+`kZG|Ld!t69ziq*;Nyd772*`ZcRyn5tO~ZK;N}Sc2v)@@v?J>!(@AtzHjvu7(v^Pt8Wk)qKD!Lh})@Q}Zd$A<btshbL%}=1X1-"
    "nzN|rpg9M9lIA=Tj%zN!(L!?x=BS1Zv4NWJ>5k?y&_#0vhF>*TDX4h_s;zm<^Ih|lpn1k;o|B|Ckf4pHf3+?;uFW8wmJO*D+8n4m"
    "X!9tj&F8H?m+DHJv@C-=YI}n&X!}xB+pnhFKzgVhN^#oZl%*X*C$z6pCoNm8A88lzywtwQXIAs}HlJNb71|Gg+1d}uq}@sbwcE&|"
    "-3xmy?LH`-wCopstYyEbhxP!Z^V);_zO{#_i}nax&)VbA?bdz?{RQn;@Qu=*h2f0$dk8;if1ua3w;{CA{>+L~dk5I6z00nq_5otc"
    "w2$eA_HPKiwf|75_9->jz95S(mLwf}vLETfw4JT@<GK`t@95Yv`cRh!3v}s_yX*3R4Z3{jd+O@JQ&(3Xkwdx$7?7zeg1)0J3Ut$z"
    "Q%79|u4r{lkUmP+6tNR@&7j+^s|Nj|YYx3$*8(WlwWMacw)B;*Bgm%fM0Q<g+NtXfZA90TTspRzUg-M6+*UUj21PdlGau_l!Ms8@"
    "8gcD)%h(!N%gsGVMY_+p^kHuC*EC*tmY0?8HpJ^X?r>KfclaCKJwE?u&G~<+zg~h`r`N$eTd#-oNN=FWdJ`Si+h7@{cS0N1$5BL|"
    "KzH?Sm}=?0P~OzDNV=*I(l&iEq)GbPbWoo~t@YV(mg?)UBG>bLcun7w4(M5bL*I&C)wkxYEp5`bgJ98jpf~j$VN&UPL7Sz23DzWi"
    "Z)j8Xeeha=zAwa{`T<B-qaTiLWA!5-%+im9Mx`Hxl;89d*bUN8q!RsPXzuA}uxF#6$uD0&2l9UXB6eH!i=iH^UqUhZrAS<*Uj|LJ"
    "ej^$5m#C|rE$8m~+f<={K#%l)(Rlse<TI!s|6pK~IfWh4F$MuJ8q~DkAi=cMprJtq6V)=9Ax<!`i@Mcdr9K7+-7>_mMPP6v=Dxv;"
    "gw+Ngw7U&{h`S6yNS6#DBy=`}A@wq(A?1J}olPl2283>gEU1SYvXPN!V3#v&$bspZfeofThWae74GrjJLqj@mD1!E)f#=OuLt{9)"
    "8p=Tn3{|Wa4NalhWN1a1hW2DKbfmflmeiXJ!$G-*S3nI6V_C}@#__cYlw)|Ejv8iATf<BW7-o^qFq>eQM=k@KH--h=g@sgXSi}Rc"
    "jFuZ#KwW8A31Np}73ey<i+>v4hOpGImZiI49i&$c>mgh<Y+_w#U{j~PVGEDLRx%rQGOA%XfU07{L8!MH4ngQ@V6pRx;V4^2hR=aC"
    "!xwPvH85mx&u|>-qlVL1vBGc$+AfB#A%A9IwBm%}9OAPK=OH-^7ZICmxCD#Ja20_Oh95z{8LsoN+^XsRZ62GSYlfg^=^7qW7sCsl"
    "#D@P!Z&Z=V$c}|kq#UD~_ce6XsHM6_HbA-=73ji7Gt`@mykuJ#?F6HPH?}~u#yDDJjHh@b8@~gMiJ&ZFxaO90(it<jOg7hDfLdl_"
    "A#^HZLskjKBA}6x0Rf+}7~*<k3DhTyr7T8_jcJRq42F)za%h?xD<Ew(vIi*|o6=NcD<pR^w&q?N+dyb;WT2phu^r<Q#*UDN8#@74"
    "jGgHNV;3mvj9sA<josL5F?Od1#$Mc;egbv*&DbB&2JGnh)*A=1Ml&*=@Qd+fG?{K30{1QBP?(Mxhe7z+I2^Sa8%H3ov+)%KGK?eH"
    "={LS6sC7RWCqp~VI0f=9<8oNajc?O<<2pe+wbuBKK+(^Q8(=XQKY%7|+(cg(H`DvZEi}x?R_zhvcCs3G5*c?vEHdt<HpT-GpBWDU"
    "Nya0Hont)80G9D{nq&L|x=zMptn`h?$zeP}X~vV#BpcbbJ!Slo?is%#ukkEbb`Eg`#!C=iGkyml*7!X%n~hi4XEOdkSBzIFYP`j_"
    "-{u$eGtDyoj{?TuSvDIVLA}lRn3fs;rdZ=sY9Om9AQPmQ*}V}T$ZBZ!$r5zOWDQlzTHXw_KsNHmHr09A%oAK@h2K}UL-(2-gSgFd"
    "EHt&`0E}638a~`1r=wYxoB{VIGAp)qGTT@hISYEPoCEhHxh{moavsD*a(y^|mm9!zN@nb!soW5*>2eX`Q{^axMlw%~y>cZozLKj@"
    "Ym3~32Tg8@xOs9jv~tSTaI}_NpzgbJD`ePZo)xR*c4+I7+r#mR+yT@~W(BZY?u3|6<jzRwE_Z?cu-p~&gWN};NWR=xpvGBpKQ#8r"
    "{n7Rtd4NExpUVRUD(@-}LW_~|V1$2{Uxs0=%o3tZ9*VLt@-QTQCl7}vMIJ$W<Wclg9s_-~JeH-4JPr%$%i|F(kzYg7Y<U9o`SL_|"
    "J>=Jc1@a^|l;p`|mZuQpH$W%kX*5fo4*Vd`pr|~Pobp^`EtcoOWRmAYvsGTeB1v9EzsrlMLVgoyEib1!@=8P<@@jsC@>`(G@>-ye"
    "{2uj|H$u5BzYp^s`9qjT%9}tgnGw-P^2f0Dl6S+ICGUauy1cJuZ$GrJ%8VzyCm%)P8}jGKen&orCEeuXD1m$eiEHJPAf0>)>hAKF"
    "sQ*m<3f>&~G=zHc8Ax;Fix3;jjE~Nezhj?5{vOf=`6`^x<ZH0KC*Oc(fy}P?X!$4FFW;p&`4<{1|4RMj{|S`$jr=>@o8@~9hRT1y"
    "c1XSt!x)(X(y8(Th*#vlYDVfI`Q*Q;ll%|8D?g<-<maG#nI%<;%qG4`MUsgz!xBbd`kO>PP!mjgMy*T+zG?*BHOVy3r0^9hFISU|"
    "8)<UT1``8XlT8tL!lo3&UN_Z(w9}LZT{lxYJCvpjF2Pea-&Btdnwr4;jj1Wbr>17m>^JqMsisjd-Y|`ZZi9&(ng^!I?CYD}ppa=g"
    "g-tW*xM?<ZG0lNtj%hAqJf?+|ZCVV|d!{!Lv&giH5=}cO#>8uWiRm-yW;)CpJ2}6YzF=F^#H;<X=_HJeOsDC&=?wKXeG8gvIt%x2"
    "CI;_J=b?ScbeZqJ!rN84XSzmC(~X)|+=S5C^fNUx-QkTfzd0txpMNktgl47b5d@Qo&ClDWzv-swAI3mTPl15x8Mub$5T==4K=@W+"
    "&AmwxA*dBKP^2)(^-R%#3KShI1qzSrUd6yOL16)LL@_~Xt2n5g;-qFu48<t%{7l6~CzM2fuHvS9N)o?cB?u~3LJ%^PFgcWD`ap@$"
    "FeR0hk-|>cN+q4ovJV!g)CPJfS=2_!rs+y9B`WohI$5a?OKYV8gx8e<h%1yrwhxse*vBYQxW812Vd$f<6B|@Y;rdQ#%;H!n<L)Vp"
    "hO|>E=?kS=pix_t7BF~~mZVo&@zxqyZlw)_^GZ92dZhz3S32_PP83qQKrJX;VW_3_<+-a2p!v!mn6E2?p?^~uf-#aZ6whlZ!_YZJ"
    "84h=XG6Lq>3fl{!GLm*HqZry$MngQVi~)CGEZ4}8<}_tI`IJeBo2g7jfkl}Dv9>Z5x@XE8bXJ*08f7{IdCCl`R%UWLX48iX8(s;@"
    "625&YgeeMxCo`0{$f&G^*oEPGv$BaKWee2%6b^vwR<_p+06T%*m0k3wvIq33vX8z|K85SDasa0K%3+?>%5g|q<piBqPO=D9cu99w"
    "IND)SzJfkpIgN}Dl{0Y5%GVITQoe<LrE(U!FO+j^fGFpIk;)YT^KU3W!v3#v2h>=(F9?3S@+YQuRsKTkI^{9Mca*<DOOz)(Wu8I^"
    "n^iQ@Omx7^Q^#dyn{cg}*W`G!g(Nd;jeN6{rkmONTVPIrHOK6RWwY7GD%~7LOo=%euRJqHkh0dCg2bKXG)NWZbh={B0MgA3Xqvf@"
    "L~}#xZ7$|DV=jYkxVfB$n=2UjFjqooY_6h(<|Y(xZp!7FQGvOds?E*$(XB~u<`-`6K?lvfXo<N$(AYcx!dUY_+HM|6^UR~U7v|St"
    "I%$4`@0-Tk48CtB<(ikVZE0S|E`@nL+c)NSA(+jZf!EAip#9yvjRu>yvr036OsCDeX})<cMa>7GxnVvCVT}1RI$=HmG2P5>V4wLE"
    "=$82mZ7_dJ*UjfpJ<5C@uDRw5jLVo=nSX8m4$zygvHxoRk=2L!I@foTYq-UA{z?_*-=NMl^BVu3`FBb*->09=e^SW&fE)P_j(%c("
    "ipo~zXNb)+{|og7^9#sf^MBCHw5aH3ixEOCOB_3MmL!N%EkTG8ONfdrVG39xRAI@4Jk3%Ynx8CeWzV)Suy3{GP-{yr9kkS?N0vN3"
    "=FpC%HH23z-Pkj<bcc1cr3ZBPEj@vF%V4NYmZ6Buu?$1oZ!N<iZ?=qp*w*q23{Na0Ic#DX1$t~5&DN)7oIrCfSjMCJndLRuyICf{"
    "FvKzu8nxwh_PQ;TsIFx)PbbS12Kp>hsjFoseQKFSX3IRN=ULd_6)lS>%d!OedX}Y-5-e-bzPsfucurZ~hW3tS9mKya`?&mN`qFZZ"
    "OWvXJmix5C@+S?pu$rm1Jb|#p@(%-@Ruzr6>Ojk_dfI6<P{3-3q0H)F3*73YFRgJ@VdW{h%36yCSvey1oiz>OV{08?h_w&~wY3o)"
    "w3d?9%9zjs>p+bB%{mxKqpU;NX0yH`(C$1dqZs?GWB7sAvD_)^s~j4zj-#>G@zmAI!K&`osqBeaXQNXi>w3zv?q>ANdXBv<>oo{P"
    "R`x#a*85b~`heP5|K|UHcx_u*nh&%7%L3Z^9EMn%3RK_5kjxyL70}q?py^|CA-AV30mj=l_C4*kBy<>H3&NFY3q$|hRtwq>ZE5U1"
    "+0xl&va$BtXv;y&c3UpA6K#1=U$7OCWQ&quYeZ9R6=bnhk;m4NOt#JxW9!Ktjjb0=u=S=(wtlq1HjGz?Z8$x(y#m2z8_DReZ4A9{"
    "n?SGGCh|R#_!*P=zL`)zv(17u!Zw@bv289irM7ttRoIr*G=4etx2>${z$#j5TaTiU?Ohm(Z0|w1X4?pZ+x9+0k8LZ;9JX!9oo3q("
    "{ZiXU$o1HELVv)v4-LMvF}eZUCpCRKP}7NnH61&~EjZ3SIms<J#l8B5<+tryDz}~GZk?y`whP>~YtXN=@xsfqU8je(8x*v$-{iL4"
    "W_!r?6M1d-*tN0!!8P6In*QRN9&$}D5Vy$o9}HP`4l2M-bj~iY>amL)BDJgOu-$~1eRc(gfSvu|=XMJ{x7(nvwA&$mZg<cgd!j(K"
    "8`|C2ILhupXn@@dX};Z$rL*h-1TyVOP%pBFkTThxid{|Z94_c>FTj7Lc6Oo!dkLBBrTpKR#@WlrVXr2uozXOtofX|wdq*J0&hC-k"
    "-kHyLA&b2S&9(RB{a)m>zl69rdv6H2_8Pp_K9nzypmz3&9B#F<<!ZD~qFDP>7X0>Uw8=i58rbK8vhDL~TCg1E&h{1X)U)&JYG+@?"
    "7NvbP=qvkM$jY>@t*LJvs{lK{xp{UDH`})&bEkbfy=~tC&3*evh+S>p2{FyS8@OfPLyzryVcKrrPgCrlKyup;P=@^|ow0vj)92%`"
    "wYQ%@d5--Q-2LodBKDsBE2#DM({$Z_2DVQ2uOYl=|Ayw+zlFHkeip)4_H$en8><cNmtZ?;XUSS%XN>=h{R&;M|G>?=3Ld&2dHabL"
    "+3%8UzgN?+2Q{64OgHUMAqn<>AysiOUHi6!-|1xsqcPPE4P%B53#B=%^s2)KO;1M*4Bt2sp*`nt(?ExZrZ@ty=QtSd+~Ei^r0$4N"
    "14k+a9d!r}M&jo?IHc3tQ30`|qY^fUgLxOd9MyEz!7%z>M?ae7n8vfvF_UbLc{I{7pRyf`;dsrloXQ<5NN_O95O%EQc!y&x#W+|k"
    "r8+*~V7cQ%+Tz$mZ5_M$>>iRF`)jUz!tFT>?JUO;_L?0>sm$>?H~tH9IZjf(<1CziI9TIPa-63}jtex-@jcYr9ha%n@dK*}2ai%q"
    "$2B_YxQW(t9lRa{$8CD%_=(*Z$Ipmg@3;d~E5|Q%%<(HI-SIz;Pdn~Gx!`zALmmH69mg}+GadgTGTQM1F)ba;c{uJ=(J&{`2q*U-"
    "!O0QUZcYXsoN9)6of36&>R~wMG{9BIX@oT1DbrG?iGFh`RN*vJzSBl7XDl^wddTSX(|%_FbkG^0hRzh;(qUNOWaILwGl%v$bAex-"
    "8~{1%tOxHhXMH67=PZQT;w%ECI7`sFqqCIaosFUH<1B;iiL)G`p3X`{mN~1?ptZ9N`-}UXZPC85vmGpVoE;&oadx61&d$IjXHUMh"
    "A2f%YLt(z}9F5FE=NRM+b&jR0&hb>wIh~)uuH0+Rg<NnEZ;Ppq^Gy<+%SiA1km@_P@sK%pL4Dh~o7B#|G}8GAcj0hNe;9T>={(1C"
    "+<Ap2I&aYeCqu8VI`6@A#mTPIRp))+TjvAFUpiTxb&Fx|C&o&)7#p>Y$!9ei!zOa0n39^G#*`jYMdq0HbTy_A|Iek07+$K=V&0-U"
    "F>C2T%m&&M!;G3+F*_mYV>ooXJmwP!-^U!Jn=y<*U5fdRDCQoGV@AZG7+xT+#BfZtMa(n4?O$pb!@gNCR;0(VYT6Ym0j*+9>?X&W"
    "=};`MolCJ!x)~b_VQ#FOq}VX&V>9_mJqpC~0*J;|0{_NVQDJN|njPDkWk75jh(luALeR!`q&czO;j_f{K-|e#j(uN^eF@pCVtWJc"
    "#14igDRv0d$6|+aox=&SuTtk&j<Ceef-W_7F4c}*Kryk4=t1n8lo`8>7ilc}#xKWm1aW=rQ7Vl+Mgw9`z}i0cD=LcRP+@B9*A$3j"
    "F}@{E<XA+U29h~WOH1PP<cTv;MO=`I;vy6u#{lisxLgwAcrlm6F-jGPt0KfT;jJ0TalDGh$MuDr8^;l%p>YH0X56c6{>4q=*%&t!"
    "&h2qCpc@!BlP$iuSr8&|v#Cei3XX8bv2A}LZX4vqaXZlLySP0t^o!feJdL>h=)WcIAY4=94#7|-?lb7N#vO*?mpF#(2gEU2NO8v@"
    "9E>|b+v84gC@=0?7L;*U>0;b3eC9W9|DV(;?kS7q_$>0oN9kfb2VWM(ms6*BmOe4@9H>>tuj8W|Fl~(IWjsFqPYTCBAYc4LDvp1`"
    "Fh~4<WONZpE(0xf$)I;#j0jzJ+36LRi`KXp{oCQHMGIZI?9aRE(qI?Q!-cLwdhX)YHq{lS3Re?~akZmPE=FnUxHwpL*fo?Vn(GzD"
    "6<w3)lxqsRwJxTJjd#r<lWQL3xEKL(y+b<JyOiMC%E#Mji|YV6T_<ZEa*Cp^ujm)oIgWF>&V$shi@+h*WvJJ?u0h=6`jJXqESL1I"
    "|3R4P`U@J#^$6J=U5}wPxSlXD>w19(v9AAMnUFy6s1ww1EKXntcyWT37A3F~lbxWz)h2;^dMv>T-RuNE<t7Bkk`ScwggRtO$fcZw"
    "0-BJ(Y^PrnT9A;?icj|D|GxY`m<tZ!g3Mz{c#n@aa^Y?Kzk~nxumP2@m+#zPb0<SG-y|F(SHf}9C7h(#gj2l#HQh=$&&L<|_Df`A"
    "Zk8_L2E-W&H#zE_aElrw{0`hqctC3sINY=&f&F@R#c6e-37DR!P)?$mOo>+7l4#@oScvNqIq;O2Kv{_%I+d7Aof0DylgQMbI*F-#"
    "z@YgziN!4A5?Okv5*tJKHL)2N<mk$S#10gn*qL;R-6$ckKUX(^s~*Hv59a;Rv@(&Au#1VW(yYYsJZg!rG2E6o5yF#1M!X`4)99VV"
    ">3jpf+mng2_>P6p<|QtI;7VLfHxidXcQcV4-{Qng$atE#8Afa37EqVOZ7_VD$o|!i#NCK}J#h~#A15-c<Wb^&cy=Xz0{t(EhanA4"
    "JW}(_qqHcIsQ@DrkJTJ~Pvwc1$&&a3NBt77^1&TK;tSFzGK}O_k>Cd9xCP#4(djnwv5Air-e;jT-R-0aZVqF*<M`#c<Eh;3WkR7l"
    "Oe@{Vl;w_a@l<-xol|o%kK*0=q;uCJxC{BelK-oD>jX^~H!F(H?k@D1yDL}L9nvy4^D5T4ds4CcWoqUgLJl{xB;BuY`SCTCP2dJh"
    "<k}~5W2W%_T-xNGNB_F#Q>l9apXVVP<X+5E+WjV9WlBy*_gWg_UPngvdWf-Z4radTevi`K+n8GEW|-g)_YP|4-U-`$_bzA}xj&|V"
    "+<PJPce9!Ns{1pxA>6ERZ0;k}*?p8WZpNgBx{t9)a~~(W`y{P)f6EU#%a6XmO}fbY*I{bz=4sg1&C_t4`xb@WKf&;$`)7#%bKjwf"
    "ZbtP|-Hht(a<j6?cmG9x_anwu+>hCccmGZO-0XIJ?|w>s-2Y)!Q;&+tW*&}_p7d}y*dwCou}6*g`yL5G1CJK+w;mJR?|T#sxaKh<"
    "^tXpYNhdruSaUsgROvkq7-WwV(%+tVig*&p>hX}`sfF6`q#`!a!!duslSKzS*)-9ULouFwa(EhYF%Crx@-*f?cv?bU<!J?}tEUYt"
    ">pg8r?db{K7*8+kHG5t{>QYZ{XcSK$NKZU{p}*tlk1lgP1JJ0KXAoC7m=ZlhA$dK+AinA0fYMbDhyD+HCJ3}-lxHFg5zl1M*Pbb`"
    "-1SUDE1PEqjrYt#@*>Y{_y>6AK>NTm7Y510p3n-<e9$h>N_2hfStU@bPM)`ru-WrA)?V|hgU;_^3YOW!FI)1wOK*5Kz%$RYkr%$_"
    "eLCa$5Yl50YdMXF<JgTotk55McGD!!KC1AroUwR5;T>Kq`#nb?mwCQ`I^J`PW_gY?Wal}-JKr<*=($Y&JU=kR>$zIfYNi9U^xP$n"
    "hdFXRJ**l|dmbU@BhO<rc;aCpI@|LPv}(`4Ou6$shj`KR0+{Fd55^u|4gqC&8AA86kyp>F2JP{(fiT4DhvOq}5@OnVgGd?b4Fkiy"
    "$+XKGA-y*Ruy~oqQsPae9B&#lPH#5E&E7gx>CGX#H;+zud8v83V0;fR19zRg-8gjX<+b&Xmt(vRZ$I*Q2Xld!N%9V1Sll~|qTUHm"
    "@9<7yma&&{g_GVXFg5W`g}bHq4IXhXo7;1})2Wk}DWWfVXVO6LEb8dxke_!6SMnD1_r3%1CoemnKX^AYVbZ&UEZ&b9o%HU8^n-UF"
    "gj?PNJS)A2=zZ^J{5Tfp>0Z{&YrJegwfCNeeA0V{c_H4fsmObdDX88HFq*xWA++^g;gR<KK&QMvQZw%zIGT9x!gj~YWTO%<E3dHk"
    "Ud;~&*E@KhFmmAihl@U?TrWHSao*>A&kKrS_AuFe8rV~PTIlk8I%xGiBk6r6n&so@%~qe8y7(*<@L8dm=u1S~2|hQPW%@i2+xWb|"
    "VjlzK?R`l#hryb|P|aZ&-V|R1+An-5pou=FGk)u<i}-y$4!ExO6+!m;qR@TmYXeOuADe6)d>oa__O+*RK34IPkL_jnI?>O*&V05D"
    "Tl>DQz-V7L8tCf-b7Nm$7!_YX#4hwPS?GP=K&ti)B9o74zEK~W2i<%_Ae{3JrySoXO7k)PUgjG^O?(WXn0@2e1ott^ajb6wKZ(~v"
    "iElfcCB7Z(Vfa3R<`dt?Fx~X+r}uq_SSb2FgLuowqV8kg5!7Dp`vUGf-!ZuN`A)GG@iE6E!}k@5zOSLl_Hood!FPerTtqn2cL|i|"
    "`yToiK6W6_`mRu2-wz1f_c2*!x$hd?@cjs-qwhK#<hud-%Xf=L`ffuz$#;hq`tDMJ?-%m=e&xRX#tr=+KjRP9d%pV+e)IiFcYO~a"
    "6#CeRZ|i$VX5T+F+Q%V}kNqm>GW;wSpZgh~Z|;|1Xy|7wzOUa1LxEq0>9Ah`cKFTEHS$|1!EdFn{LBGw<hQev=4UOo+s|+EvOi3c"
    "KLzUV{EYZa^fUV+>}MFhlRupX`!mSv&m_@bn+p6{RPE2^viYR<7f`&vF)i^o<?;15qwW6Ybl%^B%>I^KxD{pj`vQOX*}QG*AIN84"
    "r(FL6mO=i7(5d}PYns1~#{1dC+3aWg^@yLzCVKx7K6R8l{$mvN^I~}5{~9#Y{|&w2X9u){{{r>!f5(+wMNG2)8gxGYj|?CBYeGtX"
    "<{!=U-=d%W495KC{|WLG|Ia*={CBt?%*mMM{|!oK{~t(B^gm$V#Q%^o0$Ml=13Cr<0($BYFtAt&7+I`v#ItXJ5t#7-J7dlP2TTtF"
    "PNqZ#IH0{C;G)<-0yPL^QU5?TeH5q*xqhGo$-M&Xt=tVXgY8(Lnt5e`=BPh5&;oH{pcSm9Kx?c|4=`bFdVn3pgg|>n>H{4ZM+|fZ"
    "Z4PvWoDt}To7zBk^qv#wfgXv0o^&+8@@iz@CHgDS8-~MyK5T;r`qDRn0nqOa45UthK~R?kcs0ZXUM78j5yk%k46_XkaQLBBfT@=&"
    "17l&k9~j5DQ{Z*PXabW^-7zp3y32v7$etKr0(@#<8s!F7Fs(GOih_aFHI=R5%C?awaGpo$2dLKsZqxk0?;IHjJm4#T!<Za+0_Whs"
    "KQ)8*3~{vs|JDrLbFSzGBu|n+yONj{Fek}O+mkHNewt*X3rS9jNn)vSJ1GovRZ=oc+mg~LoRmp}lCt1PP0EE@PU0Bw>q&VvKlyBW"
    "B-NvlN%h$aPAa6SNewA0iNiZ{lPYTN?Lgy``tmk`eovYQsa+DoAW2MjdOc|gZB1Im4||t`{7D<&e4MnA%WZ@AbkcVEGHEwc29x%Y"
    "C+RSs{g(gl(UGL55RvqZwj}*aZG#%B3Ti1Ps3R$8hvQ(7S!=C>PMR8wgD^1Y;$UZx`D>elEEA6elVIEvtVQF4spJW=F>xc9OZs4A"
    "3I>}%`ZUN(<am&oNF##HsVvxnQiCnY5o|>}gWVt)gFR?gkn!=Y!CurV*qdqvUxxZpkoD5&;82ELg2U)ha5#+%j-YEn2FafWN73aV"
    "2N|0L*`RJ297kUSCqUUAoQSlEK?cVk1Ua5OGdP*v2)@A{L~t6N2{L(bY>-WBO>iEzl?CUs><RKnl>`^oJa{p5tAlSM`B`uYG*g4i"
    "P<L2xjX>A81>b^B2r^a|48DU@Yw$goRlyCQr@@UhFt|lP@v`6!G`Jc32zAPWyP$OiKW2VykV(10J>292&>jySta<D)o_oRLHMOx{"
    "wj=l@H48F>dwlR)niD*W;!VMeP$mUAU_3j>RI(*OrYc+yUgc8PYaad^ukhgis88@8hSP&jp?)R!jFjLDi2e`|ni>+|-VzdF`ZlD7"
    "@o0!)xYi*ZY(ItcFx?3mpj{X;A@*#@f?OqJh2gc34W>va4js>h;-O0kxzNWP@<81x6o9uP6r^LJ5LJZ22#gIyV6P4_cXm^VW5UBi"
    "Y;a5ur6aa+C<7n$3uOvaXIH2;`ZNz^p-xpO8_MMnWB=8m91N}%%4POdi08C6l!wd-p?ox78>$ECPN)F_H$nv%eK*8-(;uORaIOv2"
    "<idoQ;qZEh@xOJUMo=#fmC(pgDb)>Cp!@6)$FTkiRUsxb#51d9s3|wG8I*rRE!kiQwXNw$M;K#5omseqy1@Bk=p}a6L%k7mHPjCY"
    "w?h3<Iy%Jcw#?87CRl|Sh(8?~iG;hMG4SpQO+Z34GzIO~gr;K4#So_h{2ZEwjvs|)(6G=<`YSXG#-Bs8nFABz)EGx-A-|i@QVybr"
    "-sblb+JJ)hLmwdfap*&+lS7*zTnaIn>GKfN`71&UL1;stlQYCADeXgSH+~YjP6I=X6NW-RL%lBa3-q%?zd<}7x<^WgJ=M)229Az|"
    "IedRMEFfugn1yp(*a~Y&*be$2?4bX`P8t{Hyo!xs_G&d@H?!Zue#BLT13bgS42+kAS;K7&hoK!BPDbqC;aW&94X5(F4A(|Nb~qcs"
    "RpB~NcMRvC^~G>5Hh98$a5N6*LwhY;5906P`mk;a7eL7kH$=(fa1nH$g-bZv9j-w9wQv=(PlcNx*%W5-*p_fL2ere^S?z~g(2X#A"
    "4dcQr{da_0gI*1{MI<HM4xP2(_J}VHcYts^+=;#MaAyeCa5owf?nP(9FF|`a%%J=7a347G!+j|f?gt?zJb?6JjyazRv*!>Dzfv<6"
    "qmi^F%u*l_o&aHfcp}u*;n$%a5}u6C$>Av&c0N1}8N<TUp*4o*2z2wq@O;J}!wb>v^Y9|<vV~XDu<$BDe5Gr6wLmTBhu5IV*WtI&"
    "IU)Qunq3L6h5T!nLz`cPH`1c;W=MtMoyZA?_o2`l-jCTQ!k@r=JbbFAwO>N141dL~Wu+Ynf5Yxp_*>vf_#9ih;qw$9zDT)YHh&(4"
    "Z&9c4uTVD+v%fGe{0GEM;lDUu8h%8l!@RgBgr9TRKUv_xPu3x6M6w=cCE1Ahhso^NtxAps9w&4Bswz2wm40#}-AMMMbVPCh$v-A1"
    "apWX9gu0&OFu#T52!!FuoGEcNnYm^6l1u1daw(+$C3B9%&&g%fI=P&)HIn<lIy1R1;!h^`gJ({1e`q@-v%P6c9xPDVr^zoPVoe@`"
    "+Vhi#asV=U7$*rNvk%uOc_i!O<WbZqc`S$Lk|&^SM)E|?zf7LQ!Nugce13DyleaQEIQbAOsN~a}otOL#k_wW~q5Rk6iwL}%e2FDV"
    "GRwR@$=6_Pnf!>(By;3ZNq#}W2vbL&MPiU3L}C#?D#BTws)!H0T1SFhG{OXmJ&|Nsn?=$|AE`rUA~}>BX$bxNNCm}5Dyb+^O|2u%"
    "xwZ%cG+QGanGHnRz^aMx)O#b+je{ML?yxM2^n&-J$V)7wBJ98(iuA{pXk-9-T!;*WX>EiD!6ZjsW<eGiiezJC6zz&kBx__InIb#M"
    "9N9}fA}r(^Mc9hI8u^SL$wu^)$Ppg!$Wih|j<Ilv9H+Yx<_(ocPVpU_gwY_v(_}^D8*cGUzMt7Bw<3>Wx)J%C9!8!(JvH(Vb%;DC"
    "PYrK$MM@ox$fgw0?<wpxTutdnty4Pj0k4~TDP5={r3Y<KVI5kK(hK73l$WSHr8kU1%4-bDrMv;#>Xd0Pm8DEa;--`tY}2L8q=PB5"
    "*b+~fi=?+w<{`Of$^y=}NnweGls9=Tr7WRNDICHoOkou`DuqcFkrc+8eo5KN=b2WY@-;v89Gh<`=W80o`A1Vyej;<qLmHp*lseVo"
    "bS`zReBS9x6}1L(xmts`TrGB4rqtTVCQ2>NQmnOu-%Krb!`s)|NwaEkI?L2r%+!Cs7PIZkQsZf4Y9bd%byKZWAJaopIW6;HY7pw4"
    "sdYFFDwVZJ{nP>k)}$7~+A*~e+>KI8VBVHm3XPn~sKw&cD$dDGZ3g3$)b^B{+J|PP_NOzcgKBEs$_M*-JHRJCt2yyG9Z7ve2UDN("
    "i5Ju<jpM~r(wMHhHBF)=X$nQte89Q12p=?{U|MrJlh%TZbpT4!deXr(Hc4-%4TN?=8Z#vqrZExj&9qm@lQst8<usO2i_<2NK5aVR"
    "HiL50X3@K8Z`V}*4xjvxx9xmk2VdA(^Vly*O1nfzV_W`k+P|bvmuO_Vh90KtAzn&1P(?bkw#KJ(3Y9C}L%Y&_aFwO|*#b>ZVl*JV"
    "7VS)D3oJdK3q~OhPcNo==_OEJq%)-5Exn9g#`G$>limbEb$U}ONN-Lz(%Ue&mfjY|%5?Tn7o>MU;h^-6EJD&dv+tJPoe`1rH^`Fy"
    "J)O(2Q;Q4-gh?6osWhX2gp3l3$>2akoeZ|U+hh!97F5OvdMjfLWo0nl{C3875HmA4>CBe#j3#INOCM)ysa2+de3?cvWpZEinGW9J"
    "oSNa8ttpzxM5IHRZ6PhlY{zAothhL{6AjAjLI*Q@^W~AWCUX=Ao->)69h*6uf|+yp%3Q8x2Vec2aybOtzP16vhT2B@qqa;FYMW?4"
    "ZBEQRP&*4|Pi;0&4%g0y`PbU@*d41~zvia_oHuGS+48O0QK;XkT}+E=GrN3E?asWzY_>kN-v{p2<|vS}HdEX6S!(G1$+D9vtD4Sb"
    "^@M(87E8<{S^T<x&l*d8vtFeJS>qr)$eKtqvL-QdmNkWzWvxTzy)1?xDT{4{O<9{5*UDlcIU#Ecd#_nr5wFQ&KCC6{BP1Qq;_&aW"
    "tX)vtSsz3FN!D)ako5^eWm%kju_Eg<)Tvo#m=2uvHKf<FZXj_))=gL`>o%kfS^p8TS@w_0W?16e>{Li?vRUqHvdbY~%jP73;n__&"
    "e4X8l<22da%@^6tDKq<JB<#xOw-?D~!>BlW4BET0$D+>0?C~6@&St>6VfO0~n`E<nJurJF8vK+!3yME`1;d)zD{IcZQ}eS0@+;Yg"
    ";O&+DS<MrVaD+JfTly~hIxB_jpI}~+&G};UvzaR}y$(@s9X*xT@glBW9cIPp>$F3MlXcqju+-_uBT{D=q0TZc^a;(c^Mv#{R)}MB"
    "VjwNbVP|wzP8>5^au`2boRd$vIqYQTJfdLE6DrR&LNg_o!)z;Z3n({tCq;8Pjrc?^Lwv(?IotA3U4hor_0!<GVdg>9Z9<*u4xy~N"
    "9JxPScM;!OcQu`=yOB(FH&aaA?R@1R>FRz-Id#u)MtR+TC@znoo~*nK8kpCXmgFs_XdcI$)p?u&t;u_jJCe7JIahg%vQ*}=yY)@p"
    "e%K204$z`JW-@2zane!VB{Jn*qX~J;mB@QSr5p<q@^xg%kKzA9GUb=^)`BMFcc4%6yOK4(A35>|Q>Xl4bUmM~pJ4t3x}86pp5$``"
    ")sg=ugZ25#n0TJQoCE6lOplAr=bY@f^WTDPQ2yI&+2^mPXg(vK4fD5h)<yoOkWS<ug6VnwXUvn&Kgozu{<jp&zd=g=uQWKH8IeQk"
    "spv^P0a~S=2I>{{^fa@cLI>+HJ*`<iH$R~stKd8JB8&~xtIeXe9s?uw3Msc<1%>KW)0uiLYi{krCkIk|y`g+zDPQ2M`g$CZ?_O^M"
    "x3)gh=(6g6N9pyildJv>($&93&ieNV4a~HrfrU~V_;_QSvq2h}8e~Ce*C0w+4fuUEXi6~+cqXbE%%W2bmXWT(a=vRlmwcB?KBYYc"
    "4d}Ik0x}hpGMH4*m~IqwfH=Q^rAe29&d{wa=mC8~0c*`i1<ZEKE*L<I3I;*rE_jv73&xS9U?tzXii85Lui!oY=al(^t$dz2>a`2@"
    "^GVkC!Ga@{S#Xq;g3n1RU=r|@0tRkM3b<Qa3oft;Rq#FCF1Sqn3vNK|DENtfD)^ZXey^#5QOk^iKd4gyM*@@rPKk6CZ~$Of!QZr`"
    ";6FN1sG?}0h7t>X6f6voQkX<iVK&rxg*h-xD69*7R>+ekzmTEElENYq3z_dyzp$7(6_!EVP*}krOd$u4OAA}_`zmZj2MbxopDAp|"
    "-<v4x0R65)Ccpet*olJ`g=|Q~7IuZ{qr#rBeO=g#l~-YZ4%`<qfVH@A5R79Ahf%0-IOz*tp%H~6sY4-C)tVQMp)-YJDYuYK<nD#<"
    "@D7vzl!hDuY*?4jkjJ)j!(Q}R!<Wd?a0EFTGR>*s>m)Q>PX9JsL8T2>^8OksYsju}$A+hANW(K^Y{-OZRYS%R|7duH8aCuK)3Zf&"
    "Nng~SIu~^yO%dlS6um@3(GZTW6fr<Bu4ovAi&)Z*DB^D$<QKh0{vxK9pDKEtW*2c#p=;4J*y|Nd=kQ6<4BAt~?pwd21<>6tT1xYa"
    "mQlZ=<)kfIS94-LDMjy+RJ4)IMcep)JAZXzAEdiQpR%kfV)*)S(Lu^6;*by(9j41g{K0{@icZqoMW-mQ=u0kqo{EYta9bIcODtlF"
    "RM8DSxJ|Q)erD*qh(CbQw}_(y_M+d(SHy|feTyE$*u3a(Xv&M8(5|QocqJ-8S{D^*XH-r4D5qN|MwxooBWj{hRN*srdKiu2p^wHv"
    "{WKa6;h(6Bs-te&AN9a`I_iVo7!4qlA5CKJbd<fnuF((`L{lJzqUrFNqZzPVi1H^;!qF_)?nSd%)JN-}@%U&C=v0(5VwXhok@&wT"
    "tH!(00=8wMMG#V=#q?6NgnZEoN{CkRe^b&$Tk<z1qOIsrl=DrbD1VsZbhHa!>dKe8@z#Ue+mru$5u$xTrP0@*bd7R~)y?Qc#u}rq"
    "L)adjRP!^1)<rqK-!IBssif#Crr<|cv#}ms1JC8?TA0p9H-ffD-{%-^^aFYk-9!tcn`w1)3pI;whs_-2ubd=CcakmoF*JLkdpV6D"
    "%3p#AMtNq5(bK#VqUX8j1yZ7Hs@98MqL}D+Bt@@MMf4gSk6!2F8+?3|+DC8m|4-cFJ2eIGK{^$^PotuL(S|5ve6JO&H~>=2B%ER$"
    "#T0vC7*|{f<GSL;)TX!`T3c}ieOSzproOl<nTq>zIi7H9isw^YF=I`miWgBvF()Q8E#@VYQ_LU7_`R47i*d!9__n>&yLcZ>D`q7X"
    "E@qG7dhuCkb{4Y(Ijs0R#KFbvC4N-=kTX|{IhuW}Q303`*_`4VwV;GXeK>&Ms2}AtsuBH-IH&XbMx0{Ry%B4l`i=I`sz!UED{8b4"
    "7Goo3*{*KHIpED2U8EC@?(z3rN{To~vm{F6N{Xp{Nh7{gQbM7Ufpnr|3!N$1O7E3?N*|XTAYaK>WGdmI`KaVBRhDoF=DiX|=7*O&"
    "q-e<_)~h9t*=#HMn<kfV1g4Z>!<<rPF|{sbol#oKEcn<`cg>-Pf~8(MSn4BvX$D10J8@wiHFGJGR^BS*q`a1;ENDuZBsrs$33hu*"
    "-(c^$bULhuO4)CjTRMly;H7UO=qz0VZ)WLI7;cm<qphW!+Ip_E=8FuaYiN7v7S7Hq{g`)tfZ%CtV>)zWJG1y3bNib#=C;pn{2%oH"
    "m2qZQSt7)<Wp2tZ^H5HimjY!Grty^3B9x_)zN{5pDQn9jsjNFQ6w7+B+g-+Fn`l`t7#@}}OR#krGj0;fSk09UqPb;*$y@d^oi7_g"
    "=CYwAma#ciUB*QCJ7uHcQI(CMin6gRaLPFF=`CZ(a&y^o&QdMoH@Bf|CG;oDc2V6jPJXhL{RmULau21Kvyt;-Ie!k}dO3e2BeuLQ"
    "bUn-Kv5GFQPlw9c!4H<R?V3{_rKIvInqA(KlR3&;QC>NxgC&=9lqsdW2WiR&K>VY89;XtQa|ku5d?7UNm%qu3-SSn`t$YpViI%^`"
    "MBehZp%0h81H4qupKy6m{y|Mywj6qvZ>IS2k0?;izS`n)HbXC$e@)ZMnN9e9In#01mtUwUbdd`^qCka-HdgQ`POjis<r@_Z=wL+w"
    "^zT;`Lfl%>kXlzT>7{K&3uuZfS|U)pq7_^*6>Rz2D%uMq2P--tWnx7~)LvA<JOOn@XIO4lbYVBUq8s~`72T;*MSrAEuNc6=?TSHc"
    "TUIdla!m#IYf1$pw&n`{P{Q>J{(wxR;(O}EdN3xhvKcC$S61`etK{T|hn212id42?E?y<4jcO}9lB2Q{DV3c`s_aFTl^nroQ8^e;"
    "RlZC)l|!K)P{|+Fsb4vUMpV8E?bnqYRX9{Rhk2ltbNLfBl^owGuH^6IJg8hwQz}=(JiU^K^qtDJkQ!C4qj{C@K%=Q#50kl)J%DH>"
    "uls^Z9^1v0A3{v7+(hM-n;9yv+|F;gatC*z@^eUr%8Rf@D=#6=SIHjK*2=%gQN?lMgH@b**t$v~brs`(_p8_v`=E+bLYGuAn%Ar<"
    "m+n>7<+)vzM-QtCm=|1C2+i%PhV*q6FZJP7oEG?^iW9)DRdF`pm8x!VKd<Tz*Z3+<<v&@))aBQ!da*xV)f=bmReg~Du&OT#`d0Nv"
    "Lai$HbAGL2B<|lTcIP8iqhYyHHJ0P#Ra5!HBvmzRma2Da+Q1*Mm|V4qLRH&ItooSxRqdv4syNzvtBM8CqpDx{$~_7-X~4tNgj+YW"
    "Njs97OrkSQIE!Cya+5+$nQ1nGKk#B{*_4S!&Za&(({v<n|8elKS!X)a>>e%UP?N4zHDhJ<tJxzfs@B4FuUf~MTh&HJ)T?DkrPU^="
    "pHwUSDVJ(9#a3HraJ7|`YCG>cc;CtUZWw;3_COn`=77e^>LhYh2l;e}r0QDatNuSl*B#K*`9-~#y+IiYP88f)QE}D1C)2$U0Tl&Q"
    "NCFA66;zhNSsTEuv<#I1BH*4?i&krYnt%hEgdiZxs<r-3{&-2=%p2ePzB|r2cR2O;n8*erJtnbbw8xL^Qtkof%~%gGZ(evzW9tBq"
    "={&OBV+P4QW@4H{bslpuA-0z6;lbOwdq83&(ZieSJ$%?=tj97Q^WI|xnR={b!#f^`fO>eq0GsBqmU27-*gnZ4kat}2fR@5;k4@a|"
    "kjG{=|L(DcEpK@QQ=-RKobxtv^$4SL9y{3B)&rrq2oC`jdB7*O^pMbVk7%;?0G95U$03^T@iRNW@Q|_IIge}_<#B@Udz{1s-Gn(F"
    "$WN^BsDcgRf#`HEkJ}XPp_4Z7sMUSc(Kin*C~F>#Y&g)PiH(<ewCHw12e0ygckqV?Qbx%hh*ge&a?yQH#7ZnY&CrrP&Dqkx(}G+)"
    "tufhSm4j{-C<5u8&P>-m`@<#l96(l{xW}G@Fb&28RKqLJQIL)DbmLyDJx5cB=NO2K04C=-9@9+P?>UDOJ?G;0JaY8}rqIw66g08t"
    "658wuDYng?-VkZ<^kIXIo`_&Hdaj`Hp8hn<6UO}#&tTmLxQgDMJJ~kNGlBv<!CSTSjAR2hPc+_gPo&H*d&bgwPrx5ko{8LThG!Dn"
    "zVqD6#)~}nk;*fTCVQfH@%PLmN6!PgABRZfiLU0AC-f&SdX}IU^eiJ2&nvoh<=E&Nrr(*ndRAjYHBK5$-m{6OdVbX1icZ}*1GI3;"
    "6QG6NxPm4xeX8*?pif>V6zgS*7tG6yP2PH$({V2gwyyPpwRhOdiF+OJLgeRzS0A>_@aoGWT)mu;TkrzPSMKG?Ber-A<OTD+26O)g"
    "FJx_Ey^zb^>NSBar+H0b`sf7}iN0Ql>?pm~;5m40B113SBJx6v>a7<vIJ^+O{mW~&?ws<-&g&wDc-;m#)$1;qdckP;==GS~y+Ecj"
    "@%n&Wp)lgrOwDjH^kv?9<m#=D2{I#<-WH%rdBbe=w!(yjMTEBlC3^QpuFbn2Pe0{7fV*Ar2Fqrm_dqO%beZ>HYzVU9FmL1##olh@"
    ";thA_M{iKs-MuHV<3(@ehaP$(HFU^(7Ecj*&*ml5yqB`^bnj(6e7pB*WG1`=bcf!=_K&<F{q(c<7DP|HgL(X8@2wcQy+a}C;2p*m"
    "(catH%Fr9(D)!#V-IjP`a31UpzUmn7Js6(6lezm??;||Q)B7m@xZWGVji0^YO<(fPMYhK~pLTf{uwJwGb@Wf(_t`kw`!6I|yg`rn"
    ">Rrpu5#FF69rOOc&gZ<Fm_K>9a=*deZR{||8@OPxcL!8Ad>~>|?PI}nQ++IX)NUUu?)BBjn&++YvEf-SePF9p_}J;`*?Icd^G~Th"
    "4*cgspYA+vtWOX2p6uhu#tNUF+*{uVA=2YM1Gq2yxUx;655m3@pDo<K(I=RV5BqH89@##KIr<z$5Z&hrIr@M>-`@wO@e>~i{Qc_l"
    "8~2L!fhFwohV*?@6zKDfmiy|_YF~YF^fkseoR7i23-Dth7I^4p5KlMug(%WlUoeIb`4*F%?^O!%y-BXV0P3vveM?W4T4RDIQnz$B"
    "IW7fkXlVw8FD)k3(lQb)Eoc2F%go4q*;>k2ZbYWb(dQmt{v)|BKZNNKO<w+(Rxf`-j?2OG+`9Z3W&nQ}yj)45<&CWW(+XQ!y~2(h"
    "R{(lAcm-Yx;}xzrofSiID^@JUaxqC)O`&<K5NKVMN_MN#*f?ZWI)$t{i0KHqt~!qCH2SzzMfg#SlU`LyCacQn$tu`18&_%Y;~(6<"
    "Ro~zxuLc9Oezh}6*I+>0xdwLLwKYe{aSf1#{%dma<0P$KbA`sQ!DZcAbCpWh+@-N=?qlU2BwF(V_S2d_k&ax0wBNq97!l0Yo~MWF"
    "CeqS%P^U0n2LY3?b<lsZUiX%Itox2=$a=VeaGz-FddTw_t;a>`uXm(F>pd`SVcQ$)gW1yDZwzhnn?n8k)*<BJw+W##zs*Sc`r%Es"
    "@e8BXe%oof-wrbML&iMH4`$0(zrDyW`r)63`@yGm@Ow@AejlMY=J%DxZRk!PH#h<EvSA>N*#I8ur48sbHf}&1b?XM0P8l0uPii)-"
    "V3WNYkUIIWVG|GjZNp~JMmB`-@V6U6+2YFvFn}c+_Ug8Khtt`h0=#iU0~v165^rdx(;I-0UcBK8-QIxV+t(k1ZL5D@Hrnowryt|*"
    "!e(~<uwmN#0cG3ZKb1|s`%god!{3i4_=mFL7k|W;@A<>uAM7tcpY1Q?uH*fq+1%bgk%vF=-^<Pg{`+~@eSazP82-7s?at_SYsCKq"
    "KxV`^09@RHfSzm^695lnd_W)i6flGy1`MNL1E$f008iQy;6=^>-fZ$dU?pZ&(f9xi%M`E)UTXkUn}!D9?gj>gk$V8{ZUF9XfRGJ`"
    "20)a^G$4yM2OP$r7;uCR1?1?Kz_+swz(|@A@Rq^@;BqVsfI5?FfQH5eKzFTI0PuiI18_5z1OiN-9%z8qBG8aN2AUwU8wjzhje!WV"
    "j|g;RgW-Wrx>>+Kw+4=)@IWZSWCTuwyB!F{s(pdz5tj!-8RB{%+Sh?VD8JYTF6BjA17T=z;A&nX30%W2=K|OAvhu(H?sY0~r*03C"
    "?f_7q3#`Tk212<fIk15(L_x;fb8!$(;+G(E{^48@fK&s5EP25Epzdr}5#-Dxz6SMYmytmOcvg52<O{unkVv=`1iN~2kSE)R26-U|"
    "9<+=Hj0{@CnbM#Q9IFWO=V5(<HnP+#XfqN}L8)wA7nBXXilEcv9&{c$MM3$xf4s>376!efsvrdx15UFEfUclTtMJ2*Hg7`AY2hXb"
    "ecYT(E}K&^WsvD+DW)@+&QsOqd~)CXgxt3P;^Y?GkKBU+<{BP6nVtoM!LmPi0aXPrq!Ga$G%<KNSq38jb~tz~bqfxp{=q>sDtHHd"
    "3EoNbg2QQGa3YxmClLqlW}{cZu;Kd!Kc%6;pV-)N>l`ZCio{Ro)<;yj^-r3<wUffOej|r%;Om%ggA$18HfSHpw%NiS-xf?Ox5dzn"
    "ZF^|swi9gpZ5u)viQ8cETWz~YrrYjQ@wU(O_cn+hZTn7EAzjEL1S!AP5G$G&Vn+rc2y`C`=}V#z#K*UWc(Xxg2+)KjA!wVkLZBCx"
    "7?J@k+>oQRAmliCg~+ID$O-ZbIZHP}&au8*2>hV5kYY*=DWL%&pskz?fzY5q$aUQ>1fwU1)R05STk0FqKqEt%X-7yaZ4UXy1_wg^"
    "W1~HxK-tBG8eldQIY?#bX?hY0l;_CM3$!})R~i=zDZ1EDIb96BO1(m_)7j7)06&Bx?s7NuF-;A9!luhZpA(0|HC!7CSc^v}IGZ0s"
    "5e~f_T1Td#f0Ik78s7+v-3k3p#bNd|AnXVFJ8U%Bg^eSRFtqO0u$eS33_^Y*!xoZ3*dm%7hN0+C7#O2x!jcgP3rpv*x5BcpH?po)"
    "VNipK3cJsIKkSL_18MkqVc<O2hP{UG6IRF8y~FT6z6txFn?)G*ao9(;v<Pcs<5SyBX!&+Kvfhpad;WG8ws76<3MlOMfjr>K_My62"
    "Z+N3SPLgy76bckO?$Ev+_gKGa2L#2GI}mBI-+`;$X-blv;J#SyoIoBsVRngjP9>L}2&@F`oCS}3ClYa<J0VJVcIQIG{dX>=zjkJk"
    ">&{;(XlEm}@BBcfJDbTRT#xnkhZ|C8xCupvo03hq1-%XjiM3mJH);yEqh8_mbUwU09SX-VI6E9cjL7iblo8&SjKYyKjSlY*%Pky{"
    "z**sd5SN7yq9x%&S-(7dI9t1g|G-ug!qLZT!lP(@xP(50XOVsQAsn@e48yOHe)x6F<5BvDKPJcU-)V9<9^k=n1!ih6(@gWiKhkgE"
    "o#Y$-4^@Q&vvMQ+KN=U&h1Nyr<2FUWQJooK1WIoNGMBR=y6Qgc$RWa!`bG?Zd`JW|nXg9-ri=&-I-ep&lVt?d<{~DNZv-?>{32%J"
    "$1Lg<F`HgQ0J2~l0hyxn5sT=@h{co|0X(`e0^?Cy1mXf+BG!>p1h@mgL<G{jh)q-yf$lmZA_O^zh)`;e2xFsu5!>l-L^zvHj=;D$"
    "K0-)g5m6A+iHPPtry`Iomqo-t5g-Eb<M@a;HmZn7q<#^*NiX6k47!M8h%ZNg$SH_G&$TWB7Jy#FNyOM9&JagHf*|4-vX4NP+&khn"
    "8x4*?(};LPrV+2nJpyfhVT6hu3L^l<923!iAYw!d_V|bN1xD0YV1{oSauoEy<V2GNeQCL%AC~neLjf{W2L*$$VhC0Yry~NWLL3lG"
    "pp^nZi|+{Veq;*fg9aj4Ky89WR4wr28D9im=u-tgKurn|oLwh?OEg5V5@|#MI=veL#M*`m){{U0v1&WPCK@N$ik(B)JW&9y-Ymfm"
    "yfOmt(zgmgR+%8ctw|8*i06W2wowXFbiY8%iW5MM<)Gl8?udtZN{Qfz?oW>aB_%)%?k7PG($xa6F9fI9#6tk!919S_T_%8opD)Pg"
    "zRv_Oqh*3ZNLmVtfCds=<{lOTWIRU*5Mg>GD1-YcDCg=r!BvQq39fU{UxFL#eL!%NdnOA2&_5`+gXoLkE)RMt0773VxDVw;0diRz"
    "1;3G{0Jfx{8sATG?ayhH-~}%FFPyrPZGRNh@L(UoTf{vD?;!6W_?rd`ROBFNAQyp_ECfxsFRlDrsGyApSqa*C;4?u7AjN`CbT<No"
    "?0*#e!`8P1pV@l8;0yPW2)?q_00F$=+X8TC;EMASAyQ{Og$8W;R0vT2I-wC8v(N+*g+fy{m?*SFnCl-QV4`1y)@=Ar2)R@rVK=tx"
    "BDALxVNb-mg}o?G*qhg_5cc6G#=^dwm@jnZq1}c3dC49j`laQ<fuK1E2hncf5H`LlM5N7M2+?Ta2-bTm97z%(v<kw6<Jf4Ja3X~Z"
    "5#bd=3*>?j?(-+17nZD{*}}C*i3ou^j}~q~##sm?!+l{m|9MXs!J}G*0=9f5gstE&6oXtOl(5k>AsR)7a2Fe;3S+tJOCegu&qBD3"
    "Wx_<=Whb%W6X8BKeJ@O9$KQl$?66gsL0g5H)JJ%L^n_XDEd)77c!+Jj3ZbWKCPZubCPZtA5Q48OJVDEZr)aehQ8I5K8q5u0KKM>T"
    "q%B7Xi*SsKIEEY@yYLFzS_#XURl-W_R)yVe>i!xck6(oFaomMy3EPDb&2<uDAaE1@PKSjrSg)t>70*r*!dv-W2=dcw;Tvdt3g2<x"
    "!9o=qeG;~_*(hNLg2+PT<2pq8G+kssA4I@`h@h%tD6(by?;_Y{H%0cW7a~GBCPdVOCX0I05K$jCd?xBgks@arDnjpDB66Xbq9MHe"
    "zGx^rHj9R_#W>M$`YeK`fJ_7tiPfSp+^@IDolVz@#?d#?c(!N~O@s+9nns&NfIudRAkgM4nomN}V*I%$Ifww17$I7LOr2;Y+mwk`"
    ";{?}`sc0>+Xg#@#{ID6Gq`oMGszlq_Bt-;!&qoBbR*@)*hnt8%w%jX{!1WeIBXB0##oY#opte~gO5ni?5n>;^MWB9+5bcH{xo8iv"
    "5u#+8Axgoa_p+XwD2=j32RI;6B<0~<L<a%#69FzHI*e0*7RW0Rg7A|>$FTKJJjhIRoTi8%$|M#c9pNO(#Z5d#E}}Cy=d;-1S6U&;"
    "hx;Qcp!=di>{F&YBY3GPqPvhu5Z&XTrK0=XCrb2y9Vdz&a$f_{Z`?In^auxdOzom4+|^n1J9e(dgB3m1-LIFFA^MAMiWK-CNPUTF"
    "@ITN4audCyJ|Yz+IOP_iX69H?3m)A^?A(ff{zTED&zRu#8Hm2K-KxkgY~~b6Fli%o0mew3KNi`WrbiAU)5xLJ7CDS!BZt%YNW?3u"
    "B7Y#y$T4jDCK3VqK9TNh)*6W%?U6_X4tqyVqCSyRC^~W)+w6~ANIyp|qEV4c$RW~$3?rAaNmAr;HaQr%f~^-tt|IG5c%6~(vG+!9"
    "Lh2wgm{vqW<J~867yc}cT~j0D*-RFhz^=0*6M0@sBvK^ZBX`s4$UQhSWJ&xZQ`pKR5>LxDG82nVvctN_Q%JByUV!{&WFcil7SYYf"
    "i{uh{iMmE!#wMjWLtw%qYj9$3X?Ns1{FRywW=0}Uq956aHOPhSkNi%bqHr_TM;X!VDD+r<QBd0*9o2(P+@hR$*u^LpcB_bTW&6gc"
    "fo!`p3MhArD8%;0MWMlWi<-;^&!V=`Z&9JJf1`G?USX7g9z{h0s1YS0zo=c@uYVNu6$VGevFW;~1nyBBl|nP4_Ot%Os8r}+N2PPu"
    "@~A8}e-L$$Z6-z?VmE`R!)#;{b%gcXqmHqYEb2I$Dx-czyN{Cb!qTW5KIs~D2JGdib8yR|^4MHI>K90^L;=rvJ}MuQ1yKdMqZCs`"
    "l$@?c-JxYscj-#hU*sI6B+Dob0!dMwlpY29Mj=KxKqZD`Pn{Uzo#OuFA|4FATk%M85dT1xVmCS_9!(ZvK#X>a-N{aj?0lhkDjI@#"
    "8kve`U>{IN^~Jz1JBSy<<q<DI2PpQS-D1FIzl$L*93%Fjx#DFc5u*kCAcp?Z3^Ck%7x8*5@`rq-cq7&aKwMwEl}+=+uyD?a5!osb"
    "?_j4AG2V5FSfHB~aer^Im}j0BOL&;KIGT+oiDBO~h!Gp^DNdw0;w1V(ypJ}E_v8Bjo5qO&g>M!EOR`0LgnEg8B3JQoTucs!ycg%P"
    "nXmW+8w?dAkMUj%K2Z<xSvC$9pJ%;AVt|+yive8<5+i+~70cQAy%<907UELS+{9%(D@%NZ$8{55rEqa2G&{w}qAwK#D7jXQfqT99"
    "KCKo%;*kRJV;(FMSCgaoDeV*gK_A4=X}%b;jZ*PT1fIpOxZ7y)YXHN=3fNfUH_XA}x7hM;Y^g$GNDLqQtQcBAVnC^1ia(&I6t}SP"
    "12MYtFXDf>zlDU@bd*GoO~*<MI96X`2(b)_5so8)&wW;6PU9suXc&^NY-caQa4eSClc@wce#R1HS^_0_++LC)Y!oaRM->t<HLN5P"
    "x&Ix>BxnOjkjz*pS<mL%B^$7EBmE%RM13U?r=2JX#tdHK6iFDHoRompeOCfD<RS^4myINx%^pf3bo<4Uk0c&3X9*<fhe(o;IFRh7"
    "TFD*?m!y!JWG`7upbO(ANoT!KNd^?PC7En7SpwAr$q_myIY!SVpsEj$0FHD?BI6$4CFl5;ZW1J${*=J(S|!P6p-OUzj3jdMm6Y(v"
    "8<J8!bx%^p1AQe|*f>dYl^#ke$Wc<sJ$Fiwg{+i-r#C=?QFWsP6o#de=WPF%<OPpEBY96ENgXytlx2;ig({+r=vy?p$z#!WNE$@j"
    ")9Ppx*tiqzOxDqWqjg3PVg0;lWL2YK@9&EqPQKB=lh;Q>uBux!l*&Fu&*iQz(Ga*ah=#!Bq-fYFGoyjq`4o*{qb7Pi4j8A~b1$-M"
    "(Z|^IQ#ANGi=t&bxGeevG_a!2;N9P4N%p&J$YNJl`ehd~4qJAiBQD%E1rjm4rn6<_u32pO^Dbl&cFo5|@FZ96@}w`jfKh+F3w+6{"
    "U7>V&R~W2@UE3*iSCnoK2wz$30#w0x7j((QyHdz^7kZTTU1!-Oa2IlTF}t8Oc5hb+ecgqiW%4dS1gG!nfC}WU&!mlk`#dWKq>NE9"
    "MhMcyAV;-3#+(Xbz(Uu=bmiW&Vqi#w#sJdsPYfi>Z^bx6vM;7To6LzpfP8EWY`YmTLv<?vYn8>!ql6e}5_HBOt6?0om*&T$V|odI"
    "a?C5X^NfK_QyNoChB0r5V>Hwj)5?x-V%lhBOef8X0lGRT<~y4Vj_tzc17ndjGmeFMIxe<5AnCDAY%whsb#?B<j;5=zaQV;0jwOyA"
    "N4~L0c~!)E;vvQQ;wH!Xu|rj?KaY4A8wk@Ob~6v&7`v6nc8lExdnPuVM+C$QxzG0417sQt(;&8nDq`Q0Wh}A=v7c!R9-~VfUb})g"
    "Q#usaji$#zBK1jJf6NRg!#H=Wg{3+#&XcO*R<O;UI5>JvaqHOVQQUgiFmXX_x-kx@lB_t$O1+8;Bh$Dz;yB0)9*M({7k2>%kz)bc"
    "?#;Mcq!$N;qqtXCQI7-S@z}?;VqpgsLJQ0x?i<;}ccFRc8EwACn^0xEEt$smVZFuieet6|xyHM|P>&ys(kk&7&XVGXV(|zp{sE><"
    "{6rW!@soK}kN7Fv{Y?CH<S*lAvaw_QEH*nBKZgdy&&8$-@VyY<OK5sL@;#aHK5TV5ei@KS@hj<3{3@(kO&0O%$UfeWmd0<OFYz1M"
    "-Zege?LNc@G9;ovfV&jGnTH;Y7qOv#yqE_+jhFE7A@Oj~n&M+=etZJ$i%(*sv+=vpTgGQ#$x$ppi58pqUxD+Bhwi0K{5?Pj;$bR%"
    "i+{$3kK@6#wTy?nT75jUQWwP|t@mU6SBMSA|4Y8{-^ewAFu|d5PB3B9|0RHO)H4AkJS-E2($xgS52h!~AdiHZY<N2XZ&tU2g_v8!"
    "4!skWKzSem82p6gY}A~vf*te|@GgH#SVy9S_2ifU$h|fp95bNn`6mdt+k^xmo3<syVBKD}2}{_g+W=jVO#*tKeF?V_d`rM^5tE=`"
    "ljjL2SCW$Oo*h;u)L|e^fNJlqgpX`KAOYHYeu;?p>L;R2y-e)SmU|Ns|8PqjLT-t8j~o--*#2YUShii1xQsp|uEmr|%MuTeMWPgg"
    "K;jK>l@f2WTlYjL1YSveMDr70vU9)0Z*1+8_#ZExmiV2mjwb1|p?Q)n#*t(WG;9*+H=~junQ5AY3NlGaBiVRd5>n|SlLEP?bJ7;P"
    ";z<G?R+1#-LCcdwJpE~sn5`m`5XG)ciscAl65fe%N%0__Bqg$WL(*<`_D<S^$|Ol?+_yF<gZs87T?CdsNv``#fSj%+m4mdAbQgS$"
    "r28CDko15@zfF3`g~OAeJdl_K*jeIksG1GljjOlWjcnk@-9UMD?ncmQ=59~$5_YdaB!73jZgvkq7`qR0w-LKBmhNt*`QUt0;vQG3"
    "-7`e@V-lb%dyoLUwFfe%i}qC0`#lP}o{ah{uE{23n%tkZCXZr^7s*>GAvv6;Cj*_GlnlQ9jbsEU|4Rl;wR<v5i>%}v-E1y&>XJcF"
    "lqR3iEyKW4nfw$ZWAZy*bT#=s5AB_dr#d0Uo4e_!K*M%+3eby%DM*{A__4{i6c9qKQ=l97ONs<o=@c|~)0AWcy;C5Q)-44<irADw"
    "?tVB0@G$d~i#&91N;wZXpK=w+lavY!fhkCS&rP|(F(xTDdBp3KTP%!7xzEEwQy#z@NkPzNuQ`Izd*|W@x(mrZbF$eti%j<|qpE#t"
    "$bDZV#qK)@yLBJLCH40qO4fTHpr14Ly`+8nP<+8^KXm4f?eE8CxA&Kj-hMUN><83$|7U!Eg$8n}9nDL1BGc4i<eoYP-!q9*A;p;r"
    "bst443W?oM^~V~hm;0ywLi(u%aNAQ0fd@=2qcf>U<)uQw%{lcten76EGW8aqtEqSBR_c8W+o`{?VSDN$cGjkXS?`$oJDc51t!DEV"
    "sZZH>K<YCD!&8w{3r>Abhf-gVODa%tpHu&$kktQ?RqAURovI+i)LQD9`W7PesUR0WN`<^qR;n7SHCP3rc4{L|xS1xUe&hj#sjaAb"
    "mD<L`7Nr88_ETynTmLWh6PpcBg_K3#)NfRm3OUtFX<cYb8kqPu(+qHeX@;zSIt?u3>uDzJl#^ybu4y1QElEROs3ol*+x?a{icKuj"
    "+}N@@Z5(v4(-2Y(O9Sy^SK5#88Ple-QCu3zW-U)cJ*6jU^U;x~Awp=BwurW-dC{RX2)#{D^F_`z4Qzs*X@I_Vrmf*#l(wFY4yA$A"
    ";FjhO$;h<Lx`S`g?Fqo^w>0Q1#-!n8T$h$Wc4>RaDh*=9x6<~KVH(h9_G#&CVVITyzb*~7*ZH&ql$dsiLeh?sOBzJZ<I+xJ<_s<d"
    "82@W&08Z^ogV@OIv?4Y*o`!e#WLgOwPrD0hV%mK+c$WrBXjU3R$M@5ovaKxb8C%UxgB;tdG^CM3(^}bhPg)z&=IK!F%S*?Qc{{x?"
    "xuzo>urJ+}`lUlqT%C^U2<d=dr^DTto&F;wq(i%7UOKpxi_>S&q4b$_G#vo8?&<I!qS6J}P(&Nj6KH=rGIqh~`(c};gB3d{JrgB~"
    "(tl#tuyh%B{Wm=a-dy?}N=)ydBk7;XF#QWXO8=KQ{To#R3}KyNPOma7=tzbGz0T-PXETPeL0|@YzT}J_*wib-4U5N-VFm&kZ5fDz"
    "zsi^jcQFH1RqkZ0!%&bBNRAm`_hy768J3X<Hc!S+^fd#NvDX>!CXzD{4w#q$`G^G>l{7u$8m-B=&r|=*fLiFJ42XW)WS|;SeFlnm"
    "EX#Ptb1gHF#yXeroDGI#ph+8NK$##Q<CSic*Tflb*v3Btk%0P4SUuY_k=y1>OOT>69XL88vpYMRX7=FF)XWjII@1l)c4Wsh!`am|"
    "69P;}G6htS8A*njQKX*<`M)8VuofO>Cegr5#7ORECiC=pnJFa5+)qK7AQ9}!%wng0nQ%@enTT?QW}eh-1=PDF^Bfx{XP!smGV>R<"
    "+m?ymYGq~_Bp)-&ap>#ZEj9B2iaBMXO{g=Gom-L#vEy%<ui2(DQ^9=(XF>t>LFOA?>6!VK-D5M~@y@o)FXVW@mU<rOjc=&M9Ds=M"
    "0e1>HFo9eTY^Ns&BIt?KibETu&_fs`?Z$d5q@ebHk~)x~v^V!zEOjPFDKO^J!Mxj33J2$nbSMwqEFH;%lBA=_LkeTChjcvKuaQpR"
    "XD(8ZLo=k4X|i+*_FKT!^-_!~2GS)YlES3+mwLeqk)ku}E(Pm<zZ4PYjZ&b?UP}YG|4wNjC@Inq<Ts_EpvOxi$X6<1>mgF8ecqAA"
    "<17H(ULxJYrjMn`Jo3IY1%I?36O>?<N`dryC{1T`bLjyJmmb36!#D@T=r2l-kxB}r#vv*2!waM`IwQ@c>C%(5M*0h+1f;*Bc}Vlw"
    "#z|VhW+SA~mot_^11LaROe{rpE`MnSj)>}Vho#SeDUd33cjzsfU6MBP+lA5(Y#SqO;?&vF7Cz7<{m$0!vh-<87FyDkEXeO=fpXhD"
    "YY^#Y4cGk`%jSKu+{rO(62zRcAQ_Q`7cx3)2KQK<HIIY4WX<QH^;rwpXm}Rj)LBcg0YZDVSs3nmWG$u7S<BgAY}QKdeKczo=b2?e"
    "sB%{p9HIKG0Pfb970An`WNl)@zp{W3YslK6+b)7#f6fx<4l6|NH7k;bCuJd^mzV`4M%F$a<C6u1;;bww+x5vh1Qbcu5q5RTI?COi"
    "WF2E~)2v(`(UNt7$85<u$-cL<PV4cJCs}9s=Vw`G^~fzg3uuYltTK{jDRme47T4a6nNE@(w8UhMN%yo5uA%7%*V4d)(9N8G5d6Op"
    "2P4VlU^JN?Y$o@E5ad17pT-<=p~;7ak>g<~5+C-U>4!bZ;xO9D{KE(%791|5d55dW=J0oNJz_&oj-dTj9hpz2N0yQMku4N^1PM5s"
    "BOoFk0f{>CNISV79ZJ%p(`fb4nV2Hz@KGVXI2uE~N5Sh+9z~}jJ2rrp9YaFp{xLV&cMR!rt7G2eeoR2Ck42N?G3dr?j-AkbK;UH6"
    "vFGT_k0IqX^Y|c|cif$9j>9Q+Iu7V>&*P!=<ajK(9zTXPr^x;I1u{K;jea{0c__c*&)_cpjOS_~o5?<HvN_}<o6DBBWsu+&%8<v5"
    "kl|f<EYs!9WsB*OYzYmQAx)DbLn3Rx3{Uuu41vELG6W8;%V0Q8mTg4^4cRs}UL^~G0*wsF%WX1P&3Q6lJ3h)pbW0Y6332(2vR$-X"
    "7RSa?8G5DVvi)p4RfZSlwG205fec`Uu`<YGb(0+=i42Nj`(?leddYzM?JEN?eVgngCCd<bua`kHX^RY(B`cr<GSr`vT_j6cG1<xh"
    "aBGy6V>3`90%cXSTXqL)5y6o?AV--_C`N|c_d@mu)&P0^Kn4<ro(z4Kp6o64mc4_!A**8xwG6QuADM>YWewyc>!5O3CryxjqQ0_k"
    "v{&|>mS%UMso5yHFfQAW<k_b5G25ODvwKi#c5m{@?n8dr1Ar9I2FO^MJ(L`?5r-9KLoMTS_K#$l4S#iF_7obM4X0#V_CnpqV!ECU"
    "nd|Izm^M&s_EvJu4#5N<SXK6Z>X)5LoSjC_*;xRJWgo_$qElI&eU3b{3#c}`2-6ka;lcjN1}JWGb~O(44ATo7td-<BL|t<XC?lsU"
    "t;?~e^*JzS=H&pMJvC<v)_|a6nKO&_<;;c1NX~pVI*<ePxE!SF`s6HQ<J6p$+}}6{nV88ruuV*IHn3iG4rKCjg2^N&6yIUwo3ovK"
    "a-ykMP7FEc#F9-;KISj8S#S<A@n3V`^5$G2*PJ`_M-DtC@0>?uodfaLTRBkl{Wa$)h334VOF5_-_9{m~lAL#J{8Nrb_n{?a4g%wU"
    "=X|2t96%D!=78^T7DyV?Toc-tYlg{|R_5BHE@!R_S>z6()wx4yPVN}`n2VZBxxk-4&z(YnxwCXX;JdfwE~LENC1joJLE>C5YRU!c"
    "Xl5=#nFDkE*dQP`m>hGr)9&0%nxA`+{>VK<zPVtA&CIQ&!?`!<MeZHS%6&+qPFT|W6Tm@vpXf#1PmI6}NGrQfOd-<~5EaZkF<ti&"
    "M2088F<yUS2eqHTdq5{3t|vPoBi|FCpH`fBMMfvyvq6^=DD-ji1a#MCoHVAnC+%tD$p{*FQb@5U4^i?-cn|d_3(4o?MY274n+-Bf"
    "-l0z?AJDp!5Ah8u#?zCabvc{_uhsG7OS*lsjsj1j_T9acK*-)Zh3N3CQ`SiFo&s!R#i_yMb_zT!(WymbcnT=l^`|z1QhO?l98Vq6"
    "ZF!VTPXSz*c}j<XIdzjNPTixbQxAwwJ*1S=77(RB4Q;9sryX$Y({L&WoL-OpPjAGPorawFjnlv~Hk?LCN_o1JDo$Uas?)#eX7FMu"
    "&#WNdGb`!k8PKqD&LGsd_e>HcpD85y89Di!L0n|#8EBa8KLd%8@U!riEzUyMCGjk1&Nt6GQ})>rfKHvoYh!fwCJj8RrQ~xP$>>}V"
    "nVb`l(>dT}W#=SRc`llK&q01+__<gLKNm-S=l1GmU?+b+2XxBIbE$OT9QvRA=Z@2%b20=`&cR`-KX(_$tEGYG0C`(|9vUL&ZRpB*"
    "dzf|S=aKw8K&m^>L(Zr0e1z@;jF__XS849~3Yu~r1z`U;|0e+B=W*r>5qukT0fLkX7tCn;1#_Bo0i=@;7XUd9xX_(uT|l28yRa6l"
    "pbP70!Ud$eJ1zvW{^bkX=$8wSq?>smhSpx#OAZ&(fLXurl`S$a{LA!jUKdKv!(m<Xi~)?wLuj}$4~*g-c_^A;lm}Jgm3g3{j?04{"
    "&cr-G*cRsXr>ML!G(K-ERpm`0$Gn*|C=Z!C!#sp~KIHk*tUUDL%Dh;z&O654yXV1E=$Z#D_W$JpR4U5@DyVPX1prs`is@Ni75$#S"
    "hEC?MrK$OTl$5`LmgW0X-~7$AG#_ZYIr+dcf63oYarrwDL&^_lgFo^y9CXhYv&Ef!r1rA%!G`Odj~m}JKb=DJK|WfUFGajL{~&VD"
    "`B0!5oS#iS^5KC;=AWnfeCQ+h$<L#4`6a~pSFxaiEb||bVg5tRSCd{oEbHg_&*^&p3sUC)Nk8O67->(wl3wQ5kXb%#q@VK<bg0UI"
    "k0tfGZB@{j$=9&`v3$TCeDbwSIr*K`FaHy5EC8@&P=P)h|5so@w+aw3t}K{D(t^okS1_Hv6+mCaw*Z9Yfd#;P7c8M(1uJzstfH|6"
    "o5`gB((nb*WLS`h--pPu;1}Woh|TRTfQpu50dm0wNFX{CAiEG+a1XL%1pw#VD0rY-`5W8B7F4srr~=e;7+ZjGYEQv)5)`~ZnXUr3"
    "41W~7(ye?AdAI@vVo?P(Jn4@D5c-k|>dC$UGS~%L>R!-D;RQg$KPo_Iz@(s+h8J{DZ~-8W`30YWmn(pf?C3%xT3%>E8w){RcvOfI"
    "xRHg!$)*qi!`ebb%@!28QLjRGnpZfUt$hno;H|k3jGl>w^GLsN0qbuq^d+Z4IBi9RFaza<E1(`xxRNFpBIs#fxP?X)f}7G&xE)K5"
    "QP)Dm!Os<<fS-RM^cAWKFW|BZ3)t{`VG*0WDZEHa3yayry|4sVR|wg$frT3CU-$t>0)o59j8+vnkYmvZ8drpz^voi6np*?}&iWz%"
    "m6j9*Qg{(e5n)j<%_;&p%b^Hn`m3Tn5ZNu-M{Y$h*DQ;W^_3O<gi3uy*Qrm@6S66KM(>MIVz>x>Wk3-|9Md9L11E}V$*BlBDEEs{"
    "BJH9zSzkn&;Nl2!zlbQvMew*UqU6<_izwFm_9BY4&b_#V1Q)&7;M_&%cf?&30yKCrk@j7bk@O<!NElpvO)D=Ul5TwI2g<$#sNf}F"
    "YP(+oR5bgN0L=bNu>0m;x`bPJNlpVVJ%XtCB?#+?FMX#Tm-Xr8<r(zkGIqNhh)IXrxQt@ie_W0OrR;J&j(=HAYcE5jWl6Ca^(gMc"
    "X8FbaX<YFDx>gLh#iwFG47(K%hk;+bfYuf#)3aho_L~&Lgc?v>NO{GVdBTfgs34{lm$K{1;xab6Pz>_5U2!FyE(Xibq4+M97vE#M"
    ">f-xsVNm>lE!GsnwJj}vgo+czkJ%=<7)fs5VvOQvi!qA#D#i#TFGh)>`r`i~r&s)nja`a?W{4<OvRPm;BBDEs>%coGR<ZkvVkjgY"
    "E!I+FF$VYR#ZcBuFaAiW#i%D#Q{2I({fhqqrM>t&_(O6akL55Rc(EKT)X{Q;H?!mjZ}yZ!TknP32*q{ffcCq~P02&9Bh|>Q*vL|j"
    ";jUQ@k+b=7T`eIwp#F>G$Y<oryHkf8iQ(^Z@c!1xdy}ag0rfue{`9YW0Nt0P(4`!Z-wZi|lN$LT8Y>@03*=y??v<kk))qOMf*j?a"
    "2g#@6IMcAxbnG+(JI%$k2#7>EP|4%uKD1g6+SqV8;K?#MnDX-VSPu+@9DwZ{c@XuIZ>DW>cp{_ZTWPr*dZh9Ytldug<dJOaA_oG@"
    "S&nB;atS5NAz)J_k7M(>a(JMna?~F+mM75)`EHsi-%Bgy``GxQJQe>UC386p=}0+ZntSAjaJ0iTLVldw<N#UM!4%As=h9_4ya^*Y"
    "teU0r^K73XzkrmkJP)ZHIpRV=@*>?YaJ|qtVbaJ;(JtgwIDMd3?Bx&Wl>8x`lOwwEN)7;vTK+qomO~xIQx2NW5&0Y3GKl|G$=_4H"
    "9E=QGxt1+|kt63BF9)h|iyS?aqa0+DC^;Z4L*<Z_`6mC&2BS+%$fX1XoszE9r=&O8mGq;Kl7SRmG8o?|`C0-uRa^o)Zb=C$&-s-g"
    ">r`8Uq}=zC6|}DeQk5m^$gpHRoh{iwRweLM`jjAo=2L?7rgh0S>L>|CuBIf8@=NxE%w2*Q@R1UfkQbI@(%2IC98*dlQZTCoc)Iu!"
    "m_J)eWV+b`oKP`Ns080tm|)2ymEhXfl)R>hk{bMLEsZRBgMV%z+mcplDrutuC10p_DMpjCrRHQ*suO)I1xClD)LQp}GVbN2w&YTZ"
    "wpR+OY3U@|S2~@_N@tRL>0%mCx`euwdXi-+JgzmR>uFu7Kiw>a_EgW(Al=77`c!&|W|g9V%9PThlwJyk=F(D(+3uwXUk@)m1(B@M"
    "(>(D*=@~YzE(J5W6e(6!DIRUNQlJZ_m!j{fD@7nHtF(r0l%m|AUMU7iE^VUH(q{Tr3OjU2DG0PnO4~`l6b5&7DHLL@N}(d?REENH"
    "`=RA*G_Xt`u#qxT#Q)38*y?T>O4Xb%gTVOsGFXRK%Ip!TEYpd%l|hs5V;QWGAIh9{9}pYNDI2K!7|Q12vJq?^R5p?=rj((U$>=hK"
    "ayFI$o${<~61wFwxJ#8~Q*^V_bt};EmzT{0>8%X9j;G2HL=}`RMRvOkk<=SyfD>{VMx+^Kt8}w4F(;G-kV_d_fO}bp?#x1UAKP^w"
    "u;7N5#pqTf=w{QXy(}G5Cd%rS9bm&>%aC;VTy_X_&9bB9R(1>%2D6{aWTY)SO|E5#q?TQvFJ-^b?lQm(jLQJA99VXV^}Cc^rm<zk"
    "^r1{nkII1jy-|kDRz(>``^9AsX>Hjf-B~`?ZTJ)ieTL~zHh))E%l#B(Z`ihH83cCH%K&;mT&88Son`1Dzm&Dp<gyM-01QaVKGEbW"
    "L}RWP;2T^*pDUKM;fgIeU+G1IufU7zxB`u#fminGe!<#xyOO4x&8KDMhKM1TL$B*|c~=T8x2H?xfao47?}dS^ygwT}EJys-uN?T-"
    "zU9!5{iz(G?bLEeK01^mR+?XqIPSmYlXV}+Ih4<*edXSmeCcfYQW{pig7x~9uc9By1IVI0knGDh(}MC~GAQ3lqViB|AST0dNWW5f"
    "46P^!&whCMZn7@lgRS=B+%oB0`2px|l>@mMUk=cwbvc+U<;Yymyb6iElUET$|8f;DoPk#pF~(m7cO~O0{P+G>YiY~Xw^Vl(J&WJf"
    "k2JEvn1)wG(b@_zO|5{%=~=OhK38N=p9(2OR~*L%Ka)#EHsw|1(1D7x)KPJcDl1@X=2qZM`BVX8%evw<a%mN?CiN>Ii?_Yv4V(T@"
    "fxLrT1zwd46_7FQSpn3ncLh4OOBKyP?^d+2m03jxeW>UpuJ}y3760lMKo4<X#dp^4T?z4~no7Ww+ABe=__Y#M+iWTkqnlA_ru$_F"
    "k)%otOzD-b6kQ1f<(JAq0OVF8K7FYY9;LJrumj`Dh4iIz5xG`+V)CM1l^AV?RxYJgmCMPr5_!zAmBHjzxs6;Z;ebu71mdc`G96+`"
    "mB(pJWj0N&M00AdY-WqUD_eoXt-_1wRyBkMRe`7!S2c&Y3Qlrm6%<p8s^IT@t4hE+$O-POf+;n=>L)grRsBrDsvNd>T?H$yf7M0Z"
    "$`a%zt8SsjS=DXiKdUfO=vUnZ<hDvl?NxY4kySvyRB0)q>OV5M)`d+?uIT}ycdaWgK6|YjTQ^;^(|tIw)q!g|pv5(mT(Y_bFmvKH"
    "yj_~>$YNSupRW6OM;+H2$mTkPcmu8jHV|+FsHST-fG9M$@f;kV8yI{Z-!wxtx|^VUe!A&J?l-kmc?*r&?bd#%yW9d~)9SVpt-alo"
    "rrsV-eQwXCk+<iO%WY5Uxc!<OZ@;IHxAB0@?;tmsduJ@oyEBDs?#xABb_Y<TX?HNHUAv2-TyO6}(V+b<+DyjXMw)uJ8N8}{y>RyT"
    "c7RlU52&Uu_nPR*eI#ve-$y$0$NLC#R^LaoYw&%rGc)d&lJEU%H28iEO?}Xd=0AW(IPyUXjeM{dq`HTL$o;oCWd47938v5^eVqRz"
    "<QJztLXq;}kA9;MkFdP;@pABF9=~EI`zI%9_>*sR{&z#l{ym*qs^K0MS9b+&xw;#i!fIQz>S_meyj|U$E&EpYVB_o65NOP-h9=*c"
    ">Orsws)w-s<m!=ZxTbnFGQ`#3nqR4gi9Mux3oWjOoPl@s&%hK^zd`!%sTHD$Pf>_!%F_{GEj}I1mYSzy*!scKvD|gr)A6uXo=$+!"
    ">eK0D@-&Jq#y^DzKJe*&Hu(4HB^vbfcRK#Gnw?Ca{(;QkQ!vtspMJ)jdj@&jzR&X6aO$%HHu(G54a$Dr2f61L1NiLG7x&qG?Volu"
    "`p;8PYy0yIBDjA(V&kuWK4z08f4-uYm#9Yk<Yj;Ev+AV_&`K{|+33HQ!`P_k<wR1wMDJz)axL-*Fa6nK-^-osDt`$d_4Z4MNEN?K"
    ")}v!*|F@q^6k~W<SH)O1$xyhney{?CXf7(o(-Or*b_`K~Y;CSUnZvD$>9kP+Z-f-HSbwx)He1RRb8%e70^Obqxp#NPB6dksEM|6B"
    "EMe;l3J<mzrhw+3xdNo%&k8sW2NghBo>4%8`!B_Elx9*O(kfQ?(E-H<daFP{WriY%OchA~ZB>L|$#!y8>>z6eC`W4*5;9cmVH*zx"
    "(tr*Mpx-wsV9q>NWb()w#R0ahP@th5QDl*a;xJw{#Zh*Au7H%uUy9@0V~9e=)_IB(IL1k`Qk)_?1tO~}6zAF8NC8W*L;<DHAqwPx"
    "{!;*qI9vfF(E-I}$Tcg9k;70RVK`QSB2e=bh?~SKkS3a~sKlw>#TmZ9mM<w*@fXcf{Ev<)Ueg=}`p_2&SQ_>Ufa4A--a;o$0fhTO"
    "1*+3KDc~2(Q6OGEQh`dx%N1}3-YK9fpjLd;ok^?iOgh=3RPjl7BcNU1Q}LM%Zz;a${vU;qm6qhCw5DT9=tD18LQF%dguF+o65*CP"
    "N+)7vFFK{{L!C-kB3qRM*d;}YZtt@aU4l^QM!l8p<e;2@?U27cqMSh~O3(`@DHqam<znioTmqv*=|hIf4czsd(w}xKH_~lo0GTLJ"
    "GUk|a6WeT6g4b)O1m<U?avNK*GK8%MDnn_7GK^j;VQ)y40MwmTh6666L_{Q28Oc3clu>LdQv&wfR|(X5pfUy$zsgv^NtJQzlB7g}"
    "Bt{9;`mai;7x*jp&`Kr13z5ow<fKev!!RX^>djVWu+0i(CfnRr9zp#a<x$8qD37saZ{<&rX;2<VQ5t0q4N>N@-gG5WeXdGy>}M+x"
    "pE6O(*<`A+l!BCH)Ln_Zy@RrXs+8AQf1DDk>)y(nFiVuTC|7xx^%p4bA+)Hx&w9_557?$f`I!1DpWvQUgY2(-%0};$NZscuQO|m*"
    "68+LQCE}Y;mH*>z&y=sxV3f7ws03!!Pzld(fwGa-D4TWvh^NfTk8E&W343$0vK>uA`4v}L1Fz4$hPa;toC^Fhqo5j?m9iRZ<jQIs"
    "b&H0w(VUuLtT(m>yn@)8k!;phGn!4}YsTniQO;&v4a6owYbLUJaSdMEDK*dyx>N%py*)KEpfgr8lZMy8pgd7Chk|QhF|DmZP^_cI"
    "Teks{@;}yKI5n%;NX9i#J(yavnda4O;~u#+5KpN=zfo3$zRIu$qR)TTz*|$-BvN=y5{YW?J{HyFP`{cpbiM|q9lF#Y6Hx<FJ=Gu<"
    "V^M=<+g=Nl^5j}X?3UCbhODl20${5aCFIuB!cdmh4#fLWi;j4IEj-W0+EH|*b~F$0sU5>T{A$P2g<2S9Luz4|`P2fqYh8=rghA~b"
    "HdEDNlzLygkp8M&g6CZ8MTWJ@=;zuM*k&b}*7~uLV=Ykl-nIUeTN{W8Dysu)H=`(YErykCwWy^%vo;(Lu{MHjr_`dpW=Cx#U8)u1"
    "8P+0K<4_C4jI0()1E*@U@UUu+v%Oa>sHM@hC)na>Eh_shuSJA<Z|xnLS9_OD9@HWi?pynqf@%Rov8t_R%k#B=u*;9N&vgfSL8Y~5"
    "AHrI|15Ii{OpUBXecY+F@7d{dEds^{wg1rQTIkQZ*8Z#8{u?+MwcpwDhc|lU_{M;(FTFv*k&SOm*vR&cDLdbP1NUmd8zhnq-hd2Y"
    "@)rK0#aonfnfw+~0_wLgAEj^cQuTZb!}!QsD1(XK0_t<`?FHR0I7Tnu7Se&YMYR4cPG;FVYr6jq)^Ykfcr8D_Tgm2z?<6$qT@tyy"
    "J4FxPou<fl$Z#BfhX?EW4#Mjb-l0@)?z?}{9^QdP>-HW36tV9Sg8276#^3Yr9Y7U-?@Y7a529=D!I&NS9_Dn;dzA3edq11v-vb-c"
    "rS2ED?^lOvI!EjBp#V?^kj+nZMeKH=?jrY@U5B7iW?dOOov*8aCV3qK&+F^1u|aAb%1hm;yTL|x>u%`|fcq}4dqSplFUYm-Pkbxc"
    "b#Gk_0LpcU96HtEJ_pym=YF&6>Us2^buf71>cBlrsRJ^3S=~pr`&b8I0Q))!C`Hu+EPA8f7=eI#6SlfjZ^gE~>uu<ddXx!Q*F*W#"
    "s2*wM&-LSYh_W7SGr4{u+v(M#KRs1Hg{_L~r;<@UN`>F8pU!Tx>cI|sRX>xH{;5ZEjjTsN+N2)VePsP&b~;$Ugw2}jJy_qm9<dTx"
    "eIO5Qu18j;9y)lx*Kdc4R{ah(9aJx3Jxx7Cl;_o>2FvYw+yYrWm^O~}V77m+ufd2^U&}_P>)*gnuK&W8o9n-_-kZPsu!;EZqii)q"
    ")rD<BRKP>&tGa>DtFnVMfXbc+I;wOaJ=G{4d`$(D!C5s~kG`B$P2p3|R493VQ8kMPu2Rir6BE@UHfm5U*5jXDR7><|&v2C&lrvN?"
    "$tS9OxL39c;4nSaGS;7~TF$mBRV$I1SFK`GBh_lQc2=!LEf>`~HZ@dj<U<!#LDZ(g2oj;faG$7x&$?Cx{Ct{92pdxs#ri{4u~esu"
    "qb(|Uta25K1PoB25%*Q4Qo1UQW~qRZ8Lg7i5ETMIlT|>0xvCC<9H@ff{*ww}4MWvWv{H4P`l*0*Tdz9Fu}P{^dNd$KbsD@9)mgfv"
    "`h|Ir>Q`QOTvfmp*{VV|maB?*Y@O;7%o`PILflndLDX4=(PF8pQg<J&akn|D>uhyabpz!LRJYjdN7ZfJRosDtuDZwO3sn!;c%}+`"
    "r`@XG*gRGBSdV(HRXyPy7gWFV`m?HPRO|byddj2QRL{6?FBLSKQdCHCJE>l<QLYL(m4T|4KqRS@RHdq+Ln;t-RTxT^sGwbEt@=Q&"
    "sxMTe`bN`L-zh*15X~yJA)EZ5Hs<+1s!h1Z2Q^~d)740nc&RM_&Qka1*n{c;TsKe+CAwK^SMI+@4I?;RJqUlT1|-}`J)6J&qn^W7"
    "UDb2haF%+3?f@QiL=AOawGW#-RpVJsRIh<TsCpfD9i;YSGiNpOI3Ly9umw~Hrl|pjjaI|m^;hpAFExAsD|G^!Db=VNJ3$R4lONS7"
    "s0gUu%e}j*)5%zkgrho(RBD77^3;gdy;f(#pHd@KSEoM7)}3l(z16>xi@Jak)t7jtwfZvm9Hd6~lc7fKS*^O19W&Ke*yxD59CnWS"
    "Di3H?15c>0zNts%tJJr+$8Pm)w%eq>!)C|T_t~|V8mPhn>W92+f%-Rg|6BctU9YO2>hUIt`Wg4ws{VrwkExYx6QBlFG*6B6xV>7%"
    "@BdV5c<d^50~ftjYgv@8Zsg<d)E~Himb!_pN2{B8T${Rut&gie!l+euqIIi3vF#@HKWvqtMv2Z{YP^b`YJ_*YYY@*prZFXJ4MIoF"
    "8idJ4Xu6S`#ugJoNOBE`Y(HswP&Z94?srGin<u1d`rx^1V9VKP`t#5^8mNme(YSEW(;7&O&(#cMiz^y1eB3qgPS$CVYI~;{#lP8T"
    "+}P=bW;A!5qZx-&&;YR~)J)Q&IWINHg>TTnIykEVK+Q&j)UB@u;YCNyT#{<gJ8je~qWKzcECmu~t7a*QG%MM7p=K5LIirDA<#Wwi"
    "cs?3n$DU{)1a?XTnM#Q!j3-~yZ0GbnnjJhaT(c83mo+f{j%y^eS`){k7Hfdr&(Q2+exm_<!bOw8wkaC8i2j;99u=m6@vYTBepz!F"
    "+m~^_I1SSLtSM)MN=*e@HEAk!mvNKZ25D|_+yTvPcFNP-1*=?h4?dOVF|Yhl^A~N={EvH7Y7}6VYm}_ts;QwY4f@1`ns@9oL-U>u"
    "i#7G2k7`<|yQY(!HfmsHpVRz9Et=14`iJH#NDZ2Q0ol`FJR8*joa7joa6t`v^s&K+2b49Sq{D{>Q&2k_Ec9qlO@k$GX=~^~2OD~`"
    "QE>xO6Y7S3FoGJKf!t`AKwBCB&1!)BsZj%*B+rILY+ca+lcb~}gf0JQ2xq~T1|gd?G$f%fZOCNvqK0gm-f)%<H58Id1C)OnN|AVO"
    "D5I)|DmH0rxW=|08*cFUe;e+Sd&7Nt(tts);RSxb#P8Q^CU3xacd7w-*|iPtQIxI$u{BkLmZS}cg^X@Mx?yHRC$d%z|8U>S4Y+7c"
    "!*_PD&~{;C59oxjSgXhOW?Cc$mupS<Qi|4;hu_zte#Kg?1+Q$@T7syl?ZywbYi%i6i@cH6fqR&1d$83TEy8QQS|_$^)uL#6sTOJM"
    "cC9;)zpov~16#Ea?NVz2QE1jq;lRJOXnftY)4BT+?HuyZB9OOCyO5@9m-6}r+GQNsQ@fn|$7o@MkQRcmzS`C7nyn4zZn@eBHt^Eo"
    "u5HzdxZ4IT^qx;?qj=O5EnHg%E&PXb+7uQxY4>tJbL~DJ+)JCrrbD$q@xR$x_z0`DIbi*3kr240{ROEg?XS3qa<=KBy~@2pwH5TI"
    "wvx>+YmvZ=)Iwj#O?#UUT+-eF#X<|`K(2kj4imIb_~|O`@4(Az;S{86A#m`k7NEyJwSRG_xAuPk-)dj+Mq@1=NrG0v!68~Dn~%}H"
    ";lV2HJB}Ntt>ZmgwaqkK+parshwi}taM!`w&)j{D_6s|wX}_{-ruIL!@2N%K(b?FA*E<358xsvo>YN`M^`VW_Xu$R*jYb&O#y1-4"
    "(cx{4=B)482+`#?jaDRWv<CC15fRYGjdtw3t<j!cM2+1c!`FyM^RUqw?`UIx-Zr6eEL+TLoWOczjgxrhp2o@i`b6U#HVJF=0ve`q"
    "HE+7sxR%$oH2UlIK(gUfV;DQ#YfR^e@J1>9+=$G1R^tUWsA((!8@;iJ2l_QaFgvL6DtEPMtmKU^8r!*RP9vDx=^qTZ+qw@{{5<=E"
    "H9D^k<9PYl4->#__%I7p<qxZPxcWl?kDK-(TDM&$TJ(o(?E3*SDIZYzE$c%Kxqr}N`beS=?QDDC17y55e)yN5<_p)c3E8sYO{OGm"
    "vLeT(Zumx4yJ;bsebXW|`zDAoc{FWBJ8uG2Z*bF2H0&l3J3BRr(L**t#I}1An4Jkt3CNl^rLgVLroFhNrVKW-Y(l-7pe9r|?AnyY"
    "1KXPpQc2SxcFu1)jH_%q3LCEJ81MbH>1SZ4n=qVBYJ$vL6F8rTn!vSfLJ-WY2~53vO>(xL-h_N)Mib%*o0}j|7TSc7Keq{)q4Z{A"
    "ll9Gp7$}<|0-N1DpItMW7tyQcWo%{DjN${v&3GRcHm@aV^Cr9m&D(gwo#rqesBA_MbXD^K?q%N$37-F&kDxPama*lY<{XwcHRrNb"
    "Q1c1i+0y)o-7}lNa<^X1|FNB<`8$tmZb7`(phb^FEhq}kEyyaaYq18WzQu+nx7cE`!>wp>VB2FYFc|AwoN(POC{MYtWgyO>WhmR8"
    "ZW+c$wzQxXO>Y7CqUA^2v6g9U`%lX}4o_^s6ZqWX!9V@m;>rDwwXB3W)v}t0t!Y`KM?ZG7gp#!737Zf32otsbBRrbpANO+n%8zGw"
    "W$4F;RQmBXT;Y$<;>`N^jt#3m)^n5WV=FH{_pzPB-9CQNqo9mdlyEX^odtiq6+Nz3E8^(STLakSRx9q)omRy5#<d2sOJVCicD~V?"
    "#$6Az!mG<_1%3Lz)}yq&RmL_4TC>^UVCxB<Ftha>TYhfMXFEk}6?g5{dV@y}ZN0-?%UbWU>B`o}JYhv^HShInea?YJtuNT2OY1AP"
    "oY{&r`{z~#Py1i1lC2c2HSA>7`i?Cgwbt>(S*`Fq=C`U)`L<PqR?rF`B&W5BXCH1wgn(KR=Y89XI8atAf&;HwJK1i3>nFCp+X_a|"
    "f35Jgj<-S=CZ<h~yH~U!u%6Xsz;iCOA*O!34OpdfZC!C1Z4TV^NgJqaE^T;Lnl|*v<Jx+%l}}qA-FAIhzh~QEw*T6ODEQ;HVQhD`"
    "?FSzDwrvy-nAPUS7VFyp;G5qzl`YKMrg6_TZPU4rUmK!-%i3mfcki~@puDv$VCUIwi`Z&m+Y(-$-sZvXU)$i%)wlU_kKfyn9XZ|x"
    "iSL#+SO^2#{Afg*KX;92L;cY5Hk3Gg)CPvs@V4D-xv>ox$>(kRaHVaC;&ik@-Q!9d%);O{INHT+x!fbF?G*P}(RL2^p{*QrkGAVj"
    "e{OpOfw;EED9O_HM7J@p!o%8LVT@>di=m*c9=%E%LexFl4SDv%b|ai)yA%4c_8-xgv`<6V(mn%SP&=ySG`9Qlv|a6>9m?A?f%I=b"
    "fP398MPjl2FvtMyNAZ{K$Jn;2{bx4MYKNlj`*xs~|7}NcfT!)SQjFUnJQmh|jeBLaL(`|E{f6%23B7NB%Kd8E|KQ&m+yA1t_6D{I"
    "YS*%hpuGu=xxJYug|@fqmbD{6(cZy5vf2Uqd({4!CbfU%b(;47c=NmV@4WhC$7%+=WeuB!bf7}v#f}Z^(7$6NkN(tw=3UaUnXM*w"
    "1cUe0v6XEmcWl@F60ybGj!0mpI--Du>p)1uyaQ^fA3CCSD|WH1Uq=i(4eE&FWO+wCJKX31gPl9@FvfKx^AEy~eQ22-S!|ipaZq;@"
    "+=`DKM|Jzkb^lhvW=A?oAyd&&PVYKyvz13@PhMTz*^BLmcJ`*fI{VOzPG`1R-PxZ<{n<Hyon1SjjOf;h?n2awRKvSYgtYo}f~?S^"
    "a|An#=yYTK_|7r9Wrz<f=$wJ*Yv)Y1+|daFUw!8s?$Nb#E}xj&`Tuz^X>a}J$&|144Y)q#&^I3@E|G7*Vdune{!DxuzXdSy|Nj=u"
    "WLEMmgvqn<TPUN`w=gD=xNpGA?l`|i0gI1sz?-R7e*=ah$G2oA<*(mTK$c}OHh#-xQc?N_JfY_Kw?Zb(o^LalinG1}Q{dHa3z%e!"
    "z5zQXyS@Pj2Qt44GHE{jF2tm>{JSty&j$dNNYAS"
)

FLOW_HI_B85 = (
    "c-j<PcVN?17wtXSNz<fBo9?~$E^Rt!>E4@`?!717EqgCP6j=f?L_n4xLm9F~wt}LFf*>LvTV%NTZvS}68^4v`d+)w`&p9s!9xw_u"
    "2m@6bltOyJpd8XO2EEV(8O(;@xWOBceq^u#N>_uA5ct60G|0o?3sfI4xD1negYTfPG`J?935N`RBr>=`ZU(m?bTasbY7Fkd_8)`C"
    "P$n9@f;`>eUldFr5lT*y1k!kt!fl8QfnKtPcr!Ub`IMYsxSpKhbA&uV`4k4B1L<MdO;M0LQXZta)BwXZGywT0GzST<X)X*CX&IJU"
    "(F%|Qt%S3hwxMHywhL(TzqA9`L_0yQ^bsz*(g6rx(rLOzXE5YIU&5-0?qaP2-GkyE`iG`N2|5NV;2*d{Vuw(;?LZPr^HGN2c+@}>"
    "k6z?`iP?PYJM<dsfOoJRDmf0q{RA$+{0=U|&<D4nR^SfgukeH};u&@0HK<9TfFfUD4vTn!J4}xXA|PrPjE169Py{j*)I<JI&_*Qa"
    "hR93M1NE1JNznc%m;sSeFb`NHm`_H6wUC4g){~oH7wDv5HynNt9E9Oa!D-m;5}ZNBF~L_bS}*t!k~@MM5Umy5fu>0CKYAiGz`{F1"
    "5p5D$pk<QK5`p1Dci7z&dcbUpFba$Oh4B!4B}@Pf3yYyTA}oR9Q(+~w3!BML*aCrzunXF!!kG|G6D|dX3YS6TBU}f=0^ueI>VzL7"
    "{+RFpti}k>;JqJ(U-C#0KIFG7e1x3OMTF%t5ir?CWK0T?7PMKUgY2Qmm3&2Re7YzI^r<MA-@a%xgxf?hFc}u5<C2Fc13^`y5{yn3"
    "l?t%<zNie!7EwR6mqfFXe@nECri(U!3`E<36{7u6C5cYJ<1NuOsCz}fK<y>E3)&_6o%%)pg8IZF?gg=!u8URN6Jj+mMQjavCAOyt"
    "Vn+!4#NMENVxN&JJsFAPK#AfE2xf|lAj=h(fHsOtsYTofA&HwHPZswA4dST~J{L~|e8h`k^g_H2Zf@dT5L<|kLorqSIml7`Eyf%W"
    "Kft`NB~rY<Tw+AFJjhflC4r#Bk|^M=Bo&foNfBJ9N}5pkw`3-oG?I7l)f&kMAT!A>2$xH^v+X6PkmMuz3M&^$F7ptV@b8;1`5j~|"
    "c}*mhkWi|kD5*JJlDY#qQojDMG>D|qNN$OzYH2!XjC3qSmeLwXpGn*3jI<BfFP#SQSJH)0zbRb_)Jiu&qL%K5L!I<A?B+_p0KS&q"
    "0N>#z+=bF-R3iNw7?jC)g2@!X=Q1;B8)YuAl*;@e=#r)ISu&os3RxkEWaDU$tO|H0s~$PNY2?uHFg_yd9yz`TvZ=C3BMnpNd)Xqo"
    "BU?-hWUGl}>&RKQh5BT>K@Vg{Mm~<wzp~R*ExQDAkzI$tQT7X@PO>K;f7xr`1GyoTKgdmh_vLm#irgN;aq=X<P@WAlJ9!R-wsP)3"
    "c^PQAyc~vW<z0~dDId=hQ9c7ndik4BK9MhGTOxl40weiyM9h+}z}rpoRkTpP5hiox+v&1=FWJjKqtE4MAbL}Ng)`qmHbed+q+iQ#"
    "f)>dC$J0&z0Mgy^C%`>9zpBLwA>}Jfs77G{!Fh!hjB^zp(0-)wf>E@>o2{h6hc+rgA-toAgUJy^79=YbIk3H`D1)F;(L^zd0niM^"
    "3`qV`ETJLAJ0NGpW_Zq39Dw4M;_S#J&cQK7ah^U@{DAkqQ{3mdqId{nOU1vm(@+7yw}xgkVCVwsH+1EiI7m$m(*ZBTOvo-7=76>t"
    "RzYypu$EtkVIz!XhJ6tD81}=`&u|b4=7z(t{>pG7mi}ls37BN~7UW9}--hD6;cD_RT!*M7hU+0cX1E!Gv4%SkSZ4SMg!zX2eA$Md"
    "0X2pfX}2MF-Fd@rfFp+Y`2`vN0pTH~2qtTkItU&r%@93W>5ajUls-5%Ny$sVFUkneGi4m)ZzvNW_(hon(Q;)r-an`0A=Rs_!?+X5"
    "dU~Sl<%L7p56G26kcyP^Ac|DZr#|H}a#gN?s6@E|_PdoIjGX-uQoEG9M{aclZerz80VTgs9)~bjc^w63ln<a-qkPD}MEMWTJtGO5"
    "5F=v<FB@6GZkv%CA|s3<VLWV<2EngJW692_k|rB9K{(T>8wziuDG;U_&4S>H(IN;A7`+7=FnXVl*bGs$(I=268XbdRy3q-?GDfE%"
    "?=d<DNtMyhkc=~W3gdT-o<lv|=p}g?{Q<#Zqu2D4O2EsZN{jeKDhE)2$_dIKl^aAiRjKfdQ>6hiRXW5ER2h(buj=BruNo#>)qGHm"
    "Y5`<%Dt?4Zs&!<i`Vh24wUyTs)hUF(tNIe=2UXYDR;z9y;$77PIMt~hLOx3MR6wyYs=pv{Rs93UKGkc8j;Q4jEmdn_^R3znx_Y&>"
    "fK2Pv&Y*>A9#W^&u2|Hgb`uEh-BSlb608n}XpTAr-E-6tF!@)V$m^myhaA=8Xo0$zpF>><^+t6gTvw~P*Y>D~sYX4SCaC9<P`waX"
    "u6~oM)$h<3>Sb)Q)T=;QYF=u_tG9waQEy}8rQS(y>b(&7s}F(>sSiWkt3C<garGB4%U7R+*g$=S4VwBoiPb;CBwT%iEt~ot1T)n4"
    "*}SPAgC?o}WE-dc7ur|GT9|kkJ3(k@>_@}Kp;TfVNy)}ZAhB^SB%a0<FcKPfKox2{#Kz5d8a*+dNnyrs&<^7zuy8ki7j(gR6<ni@"
    "x00{%$K+~!j3maV$=vudeQ11*x{ZILDaLHCXBe}+ax;F#2GRI6HE5(<(r6*trm^LlY3v}X(71z4HGaT+4V%+%HJKv~*)&d5#LJ3i"
    "95rgHKzB4XknGk>p&gppJeD<cLFt-#Q2eM_2%&}MO^Bj2Z&A2r8ILy2D*8~fj=D9Q$yT$2Dl~h@Q}gM_Rgdsg)O^l07a)G7xdd5("
    "<~s-vYkmUeX?Rdh()<d^T+IWzrFjT}x8^?x6k0JvJG6!nEz_DnuuIER_bshC1naa`JiWB`Q2(ZNfS^?C1o3IDD};}<9#G1)fly><"
    "^-%n+jfAE^JBFrf`Il|ijwM@dIbGE@K$xU$hqPVGhG(^Q7-XX5cdT6i<M*|T>52AjNN;P`Kx&}f0L5$V2QYQjeh6W_b{ph7w7Za2"
    "soghn(kHOmpgjZ=1MLNB(Ov-}wYMR-rhUYv|6uIHD}=DrL<6P2i5Uccn>e83n29U3n7FgmGnoj1nF+7wFj)XWy2&!=UYab2ILl;Y"
    "RW#WK!7P*QP;55Y1H0QMCn3IP@)g@2ldtKd3BNTTllu^CG5MX2m^_DUugPne7?~QtWuB=itd*vozzkDA+F=?Bx@{T_<$BX3n5CQM"
    "L3qHllAKJdMl!WD)3k-`OuIoPro#|en@%P&ok~8YGkFy@eFIc)x^N`7n(mlxf)J*AU@bH~!v3G>Q3zU1zoT5!o3zRFCx|wgzJhST"
    "^bd;GiP#;`sVGyYhIoU{42aRO9VylYA!vmz3ep|AEcRh_#dKQ75kY{i5~5YQMwo5TwLvsr*9A$kt{2&zx;}m#y2+3>>83zyubV}`"
    ">J~yWU$>MTb*mtd>DEJXSht<->3H$h>Gr@dTK5^fuRFyfMRyh&Gu<T!l)B5jdh5Pse@XWpWF5Nic^%jN0P&BypXikCE(|y89`mfz"
    "J%wn$?l**w)BOn?FcYx5V`dEeXJ$jmX3q4`%o~EEW?>Mun8ko{&63IAEQO?InZOvcd|vd;D#*;NhFr~>NNCnh=4L%~z-)-Wr;^BQ"
    "2495dPM_JEbir&Dxtpz{gJvH<kYx4|d(vimL4#)dx#<(oQ!`%2qRfub60?)Q9J4PVl$o8STC*=nV)i|SnDO#2HT#8f%zlU9jM*y)"
    "Y|Pm4{L5Sd*%5Ok<(R9WnQE?u^h<Lyh(?*)lZClE%`gw98|D$5Plw3Qya>V~^GYt&z{bVA7lJ19iGa8HbSgBTMOyO(RBXNo*lE5L"
    ")>F+lLs??J9cqdB#}HSTvlD*I{4@mrnDe0g!~A<FZgOZ6lwkfF)XU9ZK<i@u8W!mm?7D?p7(@1>g$2w)Eu82d3wC~8E%XrWv*0Cn"
    "r$zioF&i|+B8Mz3${;&uQ3r~&XoCGm7M&1kEP5cYv|tx_gGC?Yr53#A9k*Blft$r@2%Ig}Kz-KY16VGx*aC^4#V!PWWAQOGyDUCs"
    "Put=U99~;|4pEB5d6*uu_!63Ii?8_iSX_aAmBm$#3M_5|Mi#%ar(yA!3M_sbd7S4UTZ`9h^DRY?R$3Zz(bAMXHA`El-mr8eBTIjp"
    "Z5d93mWgbvEO}|{vCO3@mK<g6v8*7WWh<v{Qd#zs(sBx@%yK%&#&QmyupGkemb}a~Tdsj(p5+Fv+BkC7c0OYdpYbVuXL*A27a&wv"
    "e#eC$A&jy78Nwee@502y@+Cz5Rs{OnN&+Ljl@{i;R&KC#whDs0(`qzybF5Mz_O!}_+ecOvFy3ud4a;P!R(QT;)yFo^YBDS)Te0a*"
    "wpvcrR_}u%tUjP-tB)Z4#%dodi>wYq`=-_Ba5A;JN=L1}gFMgb77Tx~dI;M#t3MFjYV{Xf;;sIMw9)EcNZz*k5Bhj(1BiO92}TLl"
    "fY{nv09TzgKjCs~LugJ~s}SpFZ369o);ee&Tk{IkZ0*M8!rG4ttQi{k#9B`atz)6+u}&bNbsosex{REyo7j3;w{cAuL=&wCX^Qm("
    "BI{Y4=5ggBT423`^P7Mj);qZHF>u&=Ki3?Ba<26kG|T#18nC`bTI(BdSY`bXvJb3ZL;Aaogm&5(0ns)Zwi`AU2>8av1*#=B!LYw!"
    "6N8vUn{=o?vMHizHZ`QMsfXZ}O&?oWo9PhfY?i@(jLo|cFS2<bMw@N6BI>5iPM-fZyCD0@hON+9o4pWDwAlxbi#7+4R%3G%WyLnf"
    "U@_L_B<;631<_-hbI|=}bA|r0`EKOm*Lj-S{7eBhzfpj#5TvkGgXFfRTr!7frmYi1ZMMPe&)A00G}}0CPvWK`Sp8(%3fVo|2^`_s"
    "E`X<z?P?gO+I~O{w%d_WVauM1v+X7N%l0P-!ffwBX=nQsJdXc>(%kknhMesLP<&}8fpUsn929%(#zJt@t{SJ_v+IHM6T1lzF0`8j"
    "mx*>Wp;Fj!;Ih<i3FO!9-i2hc9XonryKPVu+wFvCo!t@gwL1!7wcSNX_Ss#7V1nKEz_)hSA$?)TA(VsNbCg%uy%3Odw!M_G5_>hW"
    "Pue@c_Cxys_JQpqLF?>!O0Bog=9g_>3jdw<T}b@XeiGT+Pllw<egVkW{%tOC;8bG22Bs<Yo8h<Aem^At+Mj@;)cy<yUG~4gc#{1~"
    "#Me29VdUT-1u7l15cE2@!$|Dl2j>$G{=ASl@LdBOf<}s?QLc5!gvnP9`4BvIsD;N=hYo6YV1NIT!*mFn9o~fWsKXir);R1$X@bK^"
    "Oeu1>0_!&&9zpP~!xO&HOGxH9yoR-(ql~AIqg+4(ha7E@{M0d+1dfpq)H=q&^gG8i_&;|nhTvnz8bIaPN)pFz+U7U}=p1K39OuX$"
    "eVOBOP>ADN2(~+Jh1A_~A53mJvP&Q6cmcBAjz7R9!|?%(C5{h~9^?2MU3Gj3>zz&nuSrfCB>(DU!9&~0g~J^uPoDQqA@D!z6b1Uo"
    "X$;2x=ad0aqEjx69h}PeB2IPOolZ><Y;x)Z{pvIxk`$*&aP4-Q47VPqIg9}~&4WPW#DGku(>fA5y-!0<-2Lx4?S<&B(;=GZbQpqM"
    "Ck{6xPG=y<a=JWn)9<03>+~ZBt4{0~SvfsmugU2N#9N$R!lumWFUWMx1nhO@Fgn)R0g@Q!0EnHOV;~H6<_K(ub221*oHJn5?3@X)"
    "nR5XIFP%%N!nu}bx^oL>dg!L}L<m1{o(jx$UQIR5>-hCJZ-w%p^LB_%Iq%@u$9d04<6+2)oKG`Y<;>CHYUgjs*7-K=b!I>6Gv^nS"
    "?);KUT!hfR<6_Ldv5N_WU$`)I_^pc#BvV~Hkp6~CFpS=IiJ=^qG#(W$<(%mOR=Z39L@pB{leo-)K;*KV>sLT|)#Y87u5?)i(=9Hm"
    "F>0mDdobGIvJK)cm+dg!?D7eRt}X|7a=RSnY2<PQl2VrwkPW%~4;oV!wpFuTeuL?FR|A+%aU~QCxH8n@=&D5Czph3Ql)I`Rf74YB"
    "+Yek#`CwNYd~?s$8~JNod0mZmO@v~pYZi24U5n6c;93n^Q`Z{2*1C>|Y>#U{k`i6#aq#KNLC|^EcOX9Hx^(0!tKb{$`aU9laOD-h"
    "(Dh?jz3=)NBx_vH&<fY{5btrl0^@$yn@}XU{>(v+>#uax^*8P>*S}!u>?TG|pBsY!58aHR40U7M^|zZN96oY$gVk|2KL}FYA|c=D"
    "mH>@`TQ0|tZq<;by0ydZh+8MbO>XS`{pvQ1h(xyum{R684XIgfGf=kPZ6@qaxiKhc>$V=e_-}-%o7*<nPj%Y`$2D%d1?1G}#;)>y"
    "w@+|a>h`HXr2NF~5K4b^I|k_qx8r!y>~<Qijcym&7Px&wI=Am3YjV2@ix#*4K``3w0Zd)o9s$X2kAdIao^a^r_MC)nFCcp8_6Jb!"
    "_7~*;bNdf6PsY5=^4&!+KJ3mO*CBTq$A9h$q&B!S)>rGUVIaue3Z@cw{^fP<E|}Hm9t^d>J(MryJ_bUmdj_b-oqh2=?!_>9>|O`w"
    "58PX!p6AY<xV!rR6d$`!g!wA>+0^GgkIuL+B4hWrY0!N+1fRIC<_yD;tKC0@<fQu^2*<b|q(t{akPN$@g7Iqi3-G(=eh~_1_sf*("
    "{xwXVxL<>EiTe#WZg&3#$aTNZcX<lZy0bfx?asbqxBF`<^^m~nOAj^Vvpmc=@bNI`Dd1s&;4L2Zn4Re10#S#D8%)0S@S_<Xq3jxZ"
    "#6o<+BbiHu2n_b9hSf=rCN8z&y}2GdEB1QKVJF(-EeJMy@QnD(V+T|@9-s1S@L<O_z~ek^^SA<`xyN<rUU}Sy=8nhjkVbp_O_Mzh"
    "AawT>LlNewrfyGDs_<kZaoE$1GXZqdGm_`LXFLqAdgj2`#50et=~)4FxMwq{!*e{Ok39#WUF|so?JGRzL+jwl@Wf%yWiX!axeD1n"
    "o}1~R=T<u7`4KsI?g9Ph$+NJ>lcSnXJWtV}=Q)1Co|pLrd)_8j&--NV`HW9^#V7nj4qgT{=w(j_yxhp#%a_md3gYv;!nih#GQ1eU"
    "?ek*O-s{!O7w{Tj<Ks1rE_ls@q~B{X<WIcTLt*c=gL}?v4+J;74g$qq$6=i2brGiXy{<y}p4Sf$obb90L#-EE&DCDd$kyv`+UqT3"
    "Yvrwlx7M3O%35zry5a2rRgAX>L}$GNpgiKuVC*t)J;qdd#~^l=cPxzdc_+f=UGFsXq<9z53h!~C$KK`S;9bi@z`L1;fcF5^dQT>a"
    "_bhInKhpdrH*cU2?~gdt@ZL`gygwN^_Art6XCud-rA^*nQ;zpF7=P{kGeir$pVM#NFCkp*{V#+{A0aI6`WQmG$HxrD-}u<UF~P?T"
    "Qk732rTYYv$S0gFs81?T?voCMg-`ZKu^77deHbt<^l3)c9-mg2oBMPjV!cl{YBPNL={=tT*xvCOf<>jzG@9YV{Lw9+xe!kBSx6Q>"
    "%Q<b}+O3>EqEw&VJV1Szky+t$mhX9i@A)+!@e_<Qe4apJ=JOY=_7%ax#Fs%gnXf6t<9w~*y};K8!Z_bxn&BG<t*vhwBVN9lF#p}R"
    "0LQC+89E>3+Ya-EzLOz-({~n-@4E!*?Y`?!_>u2^Bt`gs4n@E31tfjtdl8~VzE@%XzVD9^IQjk$=KuL}#J0}&Uzm>dlVNVUp9K{E"
    "`FX;4mR~6C^BYYyevBiR`ej3W)UOmC)BTze{oJpIUinRc)ZA|d%--@_2*Gu~<-n(Y>tVdZZ^uaPAjJRpor6Q6-*wmo`~3#Th5l?N"
    ")BIIHv%e)M#-Ep0slN}5Py3Gn-tbR^slY!2bLaTy&{BW)B=!E45dQ4n0NVrpJSM*J@4&h%{@qaC@n;-X>pu%IUH%K{Z~rCi`TMVg"
    "`6mC3^p*cM2p9Q(Og8=;Z#nxPAGy<6n0(@Yd8EjmU%mfbxc%bKPh{=?H+)wGNFkXJAcH6_fbo$Z1I!^E4zPu%aeyz9QvyPfV-PTk"
    "UtB;mFghR}mRkZ+QLrbVfF1;JeDy&<IoSnN)BS)Z?!<r&&T#0O6)+L1o`9J&D&S4p6z~?E2w*%fHQ;>+F9tBR@j8I<Jj;OX5cUQz"
    "RA3zN2{06J0O$xfLYjc{qzt%1F#+FGP{2Ki<^?<(Ir&e>-UuXS!vcj+#RkeCcrVbHl!2C%5$FM^1O2%W3CZKYSa!7nQy@JMm_eez"
    "eE5GB*a%H&Ag^e?fjtZ?2eNl?A#f%NrGbk^itj*kH*h5)#er*J@^;`x=ywNx1X)zzClJX3kHDrY@HCdZ5qKGq*8;x<S_5y4<ZeQB"
    "EATF31Az><R|Y<VQBdITu-q2-7X)7f5j$W(3YeS=(vIY8APxy~hy7rXAMFkDN8sV0DCjDJq9M!+8V$|8pfn_H2pS8aO;903yMxMM"
    "dNHU1$^}7n@Shgc2t`{^C+7bU)Gwg7dV(fF_;=7`7$ImnI#&hFhMi^5908qw9JGXi(I9rnKMi6K@Osd4NG}DgqR61tv^r=lgqwoa"
    "F<u(9g@;DahaC3@ZR7C~v;#)}3);nlB#5InS<rqc_6D&xR2}pgMvV(%mb5156pabGNSlJ#UAqx<mBE6b8{D5kw;<~d`k6)r-GOv="
    "&^_+Xp#Oo|gB~)j6Z8n;)SzeN67)A&2fe14U;|1G7W20u!{5P73hoTH<bDmdfwDH(jypHl0d}HbXYSl!SBMOPJxLYpM;XBZd>*fH"
    "TY{sxA_<C1!C6q$1m{ArGk7fG9tV$uvrTXvjS6lfqu?I896UtVgXhud;J0W@@JcEOUQ0H?JoXZUnMl15yq_VC;KLLde4OqFpCwK3"
    "cccvdi64ynQycsnpYs>+OYq<900h6L>=4FlT|(HOSQ5haDKJC_(UuTP+7e<#YeP7GE(o!Mz&ON}gdv`!4GAJuNEoGtjNx)Nr+l&s"
    "sUixg=R5-uAwzu3WNx2FK_PFFGUOfhB|}!z^^i^UeaOc=H$pz)05Rk<e%z4Lz}S!rG(Y4b_h!fyx*u|l<RL$hAmkQb;Q<?zkmnQ="
    "!eeeYl#vLRP!8pehAJQ$7pmk%E0q1xWuY3tKa?kUXs9`<LTxBD)Q*!Q2}3<O1#sOcPRtjEMss}<-3rYld1wv^LW{VL2_ki98<mFk"
    "l1(VP_b#EcxaUF{{1b+9Toe_$mQUUS;hIn$LCK-Kh%O2J1eTwLo`d0rP>wvaLT}RNp%0+>E%X&U#iL|!KQhW{<iioFv7;FH7K{pn"
    "wcV%)NbN=?AU1qdE)y!FDk0X7YNm~&#?!%39FUccngR9RQS;$mGHMC1Y}5)E|1@en#2ZI#qcfxS^PNVWgzCdlU$G${^)rl|M=^Mm"
    "KI$KShhYLfKTHXUD9nLFk1#hx&k6J7*%#&y+xoCkP=tns1Cp?4q^=B$Ws@70$|EH#2OhV>ihwI&<<OiCYoMC2c1YHT_0rui292+U"
    "&4R`wY!Sq>!&X8q3tI>Cq_7=`c{6M;jGe>w!G3+%At-(eJC4Zmurt8LuuBvj#uI2w7_;{K!tRhd>=EOIVK1mU+yH`{a0%od;YRER"
    "hMSTw+=g`Fp7bQ#pYwVM?ZXowl!RwOcPX638zJG9?B9noI~^R}$*^pAKWxr~4?}$*d=3IX310$}55rf&uq%8WzmxFIh*%oF2cae5"
    "hhSM3&SZ64_!qEW75)`u!tn1nUJSp*3{?29kgW-4vTjoNZ;(F-f6ftf_$$bA!kHa&3;!2}YP|&h&3YLm`FbTZ5qdNDU)Nhf5}~)p"
    "iud&Vju+`2QRJ(4#p>sJcZNXq-Uzv(_l3)1eE{BQ(+8pXm_7uqEA-)1qmSe{pdSsvIeiTGr=ES;Yx;O9(I?OueIl*ar*P-$*+p^J"
    "GdUlj&w}=fK8O2Sp9gh>zJN6PQuavo)ik7M?Lv;eolTv-3-ZVM@yrkEnWej}?_=Uz-%r(grd8YZLnPEsC7pg6e@`c^p1tER{X#A*"
    "h3H-V8h*?Abr8L+-vG@{{rgbW=r=Ncqu&HYjD9Dn_51kH!?aQVIYsF&aJoiW`WqCfze6_qM_kVgeXRaZu6Rwt2np#Tw6rh6oHP-3"
    "3?@a`)5ZuF%8qcOs0d%qGx)JJg5?k^B0?c3iU_AI5fQXDB8tzA;}p;5Cz3WIg(zYymkas3l)r088d1mfZIl$z&E<()Ka2j3SVWc)"
    "OSx?|-(n*zjMxSgM(m@Gh(ml3yZawToTJSVY|CpRz5+guxD3(jh#O=V@e^oq#BEv=@rcuNGKn;RVNN6u$&g4ZP(!3Wq^lztdk>Bb"
    "B1L2<DI=p`b|Eqes^yVm>GQ}+ii_ka8`(`YkrUzgcI0eGgCiHy)<}M%?vd;t<wqW%lE^b;6M2q=kzaDZM=}Wz75P61r$#=YZzCVk"
    "k;rFsF7i2bM*a=!x+npY2T?|JIZDSYeUvSvbE8~I7v&G()+lyepGC#N{6thbr2mU5f}>GXB`QZpHNwI$s*|Qh4ML!bno3?#Z*W>h"
    "*Q3_aH&I&|z=%3Qby25C6Ll84@Te=0q(yxV$@Zw9Ah{96#8+U{<B{A8xXq0E7s~n3Qkc(*RwH02+8jpOXnPut_JrVabOc#NN3&oi"
    "nq7~l(OGb*h-UG~n&=WF&xmGjrzN@??GvMGN6u`-;e*jl@I-VARGR1xgq(`*r|Z!J5b2|bASjHU1XV)x914wQ+v*>^7UUVd4t&HW"
    "sO_RRlPG#Gr!PnseVHiw2NFl$A<O88q>g?;C8Nb88?7Vn(YE9|+K#^+C~LF}9UaZj`S)ml+B!Ohyhdk|Xmlwo=8f)v<n?GqE4PlG"
    "OXAV*z(p|neM%br5vfNXqJ5*!Kz?@gRe1e9`YzoVeUAjAe<xjx0m))m%GD8L1=)cZ#zDj}0q~d@6G8zoQBVZMB*W*;m;y*lVyb9r"
    "OdBlxVuoPe8#5Di4KZ&sKNGW-hGVu<Xw0Wjw8VS?u{7oi|H7CXFiVbMo_2T43%HoYD(QNx8*CoO`eOJ}tUsn6jZK7fYb;xV&e%+-"
    "pT$-J<6~<fTp8O8u`afi#IX~wW=!mIG#19b2l2<TJl+<^?qqN|mf_$ZWA}_S?1RON*b`75i#-GB(%5TsDfTXug4pMf*2TU?sC<kH"
    "FK&<Vgv+Ke%v^pthQY#<W5)8m##Dkz$23E_b4(v}wqs^7-#zAS4iCn#PAhuMHrV!zVYkV5%qfll#$1Ne;20)WzZ!FUr1(2T_s6hX"
    "@gNSM*>O_njpJ<j$>N-07Z>LP!?AI35H`leGx8XhN#eK~i1XvR8P<to45A=z8hq^HR-<xl+!|(#;<jO6aol!TE{Z!ym*PIBfVk5z"
    "z8?1_1fg-?A=N1E8skH8w;{`l`&mHIW8>~X+!n`3Ru<ntG$&q3`{JGX(c_u4za1Y1*&p$Vq>5*FPZXcWKO~-^*QR*>!5;BU0S&~r"
    "Q)oP+&>8U)_-Dnl3mp?bn}1e3o6Vf~xB0ilGYvE~em(!J_zfHi#qVO4G5$D*J@FSf&WXPbvp3@(LGm>IF{D%C{{+oSAi9|#;iWb~"
    "1-q>YY+oiOI5G>K;6-~90;nY+3<7yV3};f9qe#eycws^X`|b%1d`us-W(gA^d6B@u-?oG~FglR1c%*R+4222n$SL6inD``Y8aZqm"
    "bSn}*=DD44fHA9t<B*0XoEgcnp6a&*R`PfzFy?<L;U;ZQV3(>k;RW;Oi3GVWQN%*8L=B^9iB=4dCEATNI6>y0=uKl1qsTKck*+7E"
    "(&EHIDBTk)C?>IH<dANb&LvKS^3%kb2zE%EGg9~F$Z2o$DerOG#HX=Qu1VZYs>FS?FYyppo`)(U@yC%`_O0(F-X+(>dysBUd<a#4"
    ";v-nrB)))OMv@rX+$0^u*OTml=}A5)S)DWnnL$a(P*^1uqWyf*2uYIE1!;cL5D&nl>99GQv=B?~B&~+YtEBBCA3Gq?C$S!2X3{ab"
    "nRJ>Vi=<0XQW6_uT@o|0(~^FM$}i~&1T{(gK6WMj2h;t@9C+<Y=J-4`*^>0h&Tx2~%y5fEayXP*l1Brc$;l(d90+D7=aMM76vC^?"
    "W%O|}Pt#Y)jAw629)RTU<Vg@|l4rp1=j1s|<|n_6af!*xU~@Wo1?!=bR|`mZJ$Vyk@?-{PzDoXxs*?AhyEl11A^89#LCFW15$;Gn"
    "1K-=pU$U2;%uoGZGC%c#<XiAxpZtjaNq$Op$-h%u@+(SC{s+PZDF&38!pfd4DGJ1TrD&kInqmp%yc8Q&o1{3S@nDJ@55W}niBo)8"
    "n~|c2AR#3I+LbBUu>CWId-&6oa=uwg4dk^cjc|8P>7X+yJv5lYi_E%|Nt~I%;+T~Ako2UyMGYy;E#67l2)Lx|fb49_9*BQW;URc3"
    "<p@NxQcjUW%9muGa+S}!K@}-?+5Js<GIBICLXj!2;iF6yLncc#BJ)&J+K|fTVrHrb7eb)0NsWQg_o;CdnVO2&%+wh?9#R*<s3Dc{"
    "<BHUk5N=52I~S&MXLqGC=DslXAe6<a$6)k0^*E)avbgtQ>N(hkr}8XFO1&~tWG?%&)LT%_Nc|P2=TjdrE11ebP+c0&h1qFBNEB%!"
    "`oA>8kvc8gvNT)fh|^pk(Wdz@Go0oN@h@qKkW{B7Q*Rnm+t1Q6AeW@&!Q{)dd}wmg3ZSY_t6}astqx|gv{nR+OY25hYFZDhWNG~f"
    "F-{wR>}uLDKS0_PpgnCmRDv|7YtvZR^mW=>u#QSw#<*?TDni;C7RRJ9@h42%2(Ne3wv&0<$5fbhkje10!&IMk3TlV6FF@DQE->ej"
    "_7$X2X;(>+cALa$cNk4eyGssf4@r~u8^xuu$7YlEoOMWPf6)4Lg8Afh5mZI#a$sw^n#Ad5<dAMn$?1-q_vU^|_oc9OcG}F-8BI<|"
    "kD%6chC<!bqu@0?osB|z{>VYa9HgZ;v+y*1kdf>3DRe!ZM~Q9vB5FxzU?eA<e+1GuL)e+Vjqay2Byu916$pLlhasGkev+!wFR)%a"
    "{VHTD({J+0cOkl({saz>(*HvIy>y<IlQS5Jw9k-1D$Y<*YKA2RXV^23k->1NJ|l#jGa^Zq5z8&(NS@IE+|Fp{LwZIInM&;$3utx5"
    "LWoXgFr<GugLTeRGI-&foWa7H>lvRyvLS<|n0Xn;$SmXZ$Q92+vLfSa7`>NqjjS>l91YKSKrR{2=~TwQbSjg_?9)tUMW$rx=-*6p"
    "n3-o<^3^kKVEI#~ElQVXGQT@D(}#jHnMD<6j^Y$e!pvCy&g9CmoW^m!Y^1RRD9Ripm&}P=n8QcC1?lq4^&pGP4W!T9K}RzgvvAJb"
    "OEWV^B;T2*n1{^#mb95a00o&p^0l5oW}3;YL3bw0+s<bGN8&8N(l<*8-Nh_c{vOQ=Az{`iI+B$F+oxG+WR+C`e4o|ECMJs)VB4(8"
    "EPc+JLyNMQ3@prA342-A`;bbqK7?^{)=mg^W*va}w5(HXO|vf2&8)B4nr8jL)-;PFshq5*aJ!bxmUBk7Db(*~+mGb*)R)apV{rCp"
    "$S-HdK(HX2BbYtejcgOMTiGUN_w#kLXF@B@W)OI0_EM_KW|vTwy#^L1v)|*3XK#RXdp7H!FJ<q6tS0*))ntE0itM9wJo^+pPGn!C"
    "#O%w|nSGTqv)K`umHh*?WZ$IEvVWzovL8@w_9Iee{|3p{>{ler{u>&j91Z+Sa!jH4AjbmY`#Ed}U2>R+*W`r2dS6Zy`&2oMSjuve"
    "Vfr8^gUOkke29v2N?_%gQ$dzFb>y7WOI0}>YuV)tv+OWuBKhR7?BaFKbZ%y0yGPD^GR$Gz^o^W1*^SJ3hrDvulO|^qwdU*~i=2HU"
    "*ZY*I?i?O;TXT-np&ZsCU(C700esGv4F2U@hVk~Ct28&~J5JYt;hbB1{yjebDZQKXk~FzuUc++DIK$$!j9gD9_i{rR4$mD0jLXeH"
    "?26nhXy)b?!TihIG6wx}t08vGZDplWZa1v%<?^eq$eoPPFLI~A_)#t+z53jRh`X1|utRI^docbtcO6{6%>4kuWx1Of^vm6X2#;JI"
    "30HIXLu8wKh*{#?BXB*PdxGJ=+|QZb%4NdNE%z#8fVtm8XqkH*+7EK?FbJ6Y3j|TQe<ATz?rXSe^9*1!kS9XXTX|w8-0~#o_#;n)"
    "bb~w-lo;iivQD!i&kE^3<k<-*Z+D&p-i^p}#9CdRlR$jIFwa>4r{X*pjBU$vN7^TO-mo^$^M$%8k2RX*c_FYW%+q7hg}i8(Rp*U?"
    "dUIYpjGyHtBfBs!1tpDnsmSfgW8w7Yc`QJ<mRAPxxx9L0zLCc$WK~`(v@i2In0n9arh>d73eTHFpXN=W5A$ZSZYOUpEy<e?wLWhF"
    "<imMyj-2}r^H+Jx;Qn3SN;GcFTLUZWyba`)w~=h}Hqq0(Eqv~Fx}LY2GV&O_&f~~B?;!V2-eD*c@{U91karT6S$SU|K%RF7X5;hD"
    "VxT6E6~(9Xex%>?SYR2E#{$c^JccK-@`;~3UqsvU4JkQaL!afdR&h<f9kkQ)ooHje8%vDx*)V>eA4InKdipv)mK6p0$)M`|3>L)X"
    "=R<uuzYNJ|^D8i>F~0`(1^M+D+LYf+!TDX}kl#-q=1(R?{#;HAxNa4R^BG$V%iqd3-AR<cix2pOEb@<$T|Vo@dh^*uiOXmCMR5L2"
    "h7|ID8F_^J{A5ocY|noQ!_V?rFm6-;sw$9DYXPfah6_v}8ePCbCrJV8$E5|fi0Le_hqbK05sp6=IKgLpfh%ih3RrN|RNzgj0$*|{"
    "@S|x3EFaxc5J(>uuw5;PCI15U>kE>(F@*vOQpu?xo!iFJtAZlBUr^4sY~tfOcttH3rsceC$Dx4nz54~sMb9jF3ySoDRTN#Yo~v16"
    "ASqyqVNC)1_H6|pGul_MAJa+-K7q-+f=`j1TW|)3-xqwtiiv_JbbTz*>9KM~2F99E!B|JK8S70gW0{bfGPZ*5k8L5%*h!=uJC|a{"
    "vZItf_8<duV_CD3H})JOabv&Y$YAVkx?gBOV+!T$cNH2lz*%U`2yCGpoaYug)7nC&e?tp>NLv_6s=^3LEleR{VIikduIr`W3ukiu"
    "8=RJK+k2397qWCRy^xu-h(dOL;|h7NMpofDnEDo8qV0uODY@_m`mB%@I%^952m6#lhH?sj<IXAk12VrtW@jZuyx49iQb2mYNJBG<"
    "%n%S%WQ(Ami&ztVu*ePXep=*#HCKy#FzQZ`Ki;k^3Z~$q2nafhMl)<x6iXi#rI4a1kL9vOyw(-fvqYe%6QV;!z2s0d$aquHFdxH<"
    "UC{>0D!ND;i>^>q(Rcj)3)lTlG)_cG<Mh-qj$^qG$EDEbacqh|9>=ft<hXj;I&PS*kDCiw|G32v^o(0U%5m?~uj4jT%eXTT){py="
    "?vJ~{mA_KVxIf6I*oeL@)>3D&j(#n6-~)<X>3(q-ITh=<k(Z|7V%9{v6z4FiT%5<%1q><|vs)8dTu!RuI!Y~WCt>jf&QIqwm&=RE"
    "qIf0s7c<$=Tg+rbT=B;vANwILFJ|)cVKIv;jfzjuXT>}}+KVqi`g8HuBURT)Q+$hBi&+CWSj=SW$>K*N_kYaup!gZjgW^|6GcEoT"
    "qMqWvp<Ge?54whmUo$*aVgRSzB_dLlNXVf?N?S{0Ooo*x=))3r-AXLD(t(pBd6hV^@TSCt8~R98(ob$B(@0seh=e8U8R;(BMWrSC"
    "`7-P^nwI>^NO#FoM!HKGpxap*Hj-nMC#p1sRHY13uPH4aDe;DlC8bqdRSQ*9X&32AyXk)EAZbcxkhpXn&#ls>w7hf~Ig~P%bH8*8"
    "&#h7x6sMQ&r|8ndT+K4HjioGycvyNF4g;lEP}N-eH53a=@4)oq()$qQmA;_9Qr;i%St;9!KTCP<i>{1ldYKaC<I6ly<X09>+A`iu"
    "wW4ecD=^CvfN5nZ9N?A}P*hn3G{$93FnwCqi?@TynEgIf#;En)viE_evTdNQvfYeplrib>w2ar=(z44i`={&&SWGCp3yrMo8E<<k"
    "d(B%^%2jZ2E4PFAX1PC2FCWEGe|ZFSkIS=B@t`~h@+IZtpf)cr;Rh@)h3Ve%YF-h`>nW<d0~X@)KA2UN4?+A>`9yy5@=2(4DxU#i"
    "bU7mlPs`aQC@o(B>zwknu-;M5n%ouToB00aJE*0cft-f&{Ugu7W9Urz3Ha<RzW}(FUt{x8ewV@h^2cmL%Kw69W(5a`>nm7nCaExD"
    "LsDVJpi6}{{aWEj|5mt@O@$xLt6+a%a>Z!ISt?Q>tE$L>SzJX0g4R^jL$$Y}5jt5#2UGSH-6IXXa5!Eufdku$X;e_b^5LBoEJG`)"
    "SVE&J7?L?yv55(riV;t&;t&Tu6-ODPuQ)kU_XR@-73avP;u}uaXiNofONgns&xMzeD=L|qh^dtGexgbhf}JYa=BHOW@(!9x7L4Ur"
    "`a&2{83KB{G9H1t$}9wWR#qVXVr2~-s^qZ3v64kZKUWSyQCm3`HWih;@LE+aANk-|I=GSt+=j{zctcd>Hug#@_d)4g$=k||D|unH"
    "t31oXwn~<LNGfkY+gi!$o5z*xDl4iCkT}0e!ChKq#IawM2IESrOkq}0HNuitvG%sVinm&gs&c~I^Hr`Kl2@_JT~p-;mAHxpHo7Wi"
    "Q$$sxVfby;7^<yGgjGNl8>weiV<G;usvL^us(RSZt7?Jnd=+!E`>T4O`LSw{k)EoF<WMz@j#jazU|rP$vaNa>0&&#}+E%q5BJ-+E"
    "Q2ACdc+y$5izHS1$-Rm_#pJ5bxp0Zq>s8-EvaIR`%pX@hf<;NyOWq4mZNNK^s^u`fSIzOrqiS0it*v%s_^a9rl2g@zQ0c2fA*rkm"
    "hrF;lawNw({k_#J5c021gf5{vi|Nqn0(!riqmrKLI!G5+vqWz}bsKMBsO|>Js+o29yqbYAK{f9!y;40B*@o3~P^Yhc15Sz6EZv`6"
    "y$F(B)r)bwt9mKS{Hl51-7nSe@ldX28C5{_`#hejKY${)dMnAQd5Kz8y^rFn55Z7beH6;%Y6k9|tIv?2`T|*0e@$;!f5&;=e{i$<"
    "9&b9Uet=-t>PIlTTK$TGs{bQp4eR-uYGic1#*&i*#ndphnpfk=W3nay!jm<l=zdKUAD2KGHQC(E{@#`v{(&wvwGd6MX<*e~P1DFV"
    "ni;9BX=SFfrk$D2njTWs^z-q9eC`mX)=VH_%?wVw(AK=oX*uUtaQ!-ZR<oIp+0A8^OSaaWriz+NWMA{`$UT^Acv-^$S5M7LUW9A@"
    "B2_K#GO?;<_otv%4Z(|A*3x}Z%c7MpYF(f-tYtmoAGIS>p*9VXA+==)*jQT+@0YbB)1a2s5j$!p!Pug94(w}d7x3V(Wj1_6?Mfc^"
    "wHsmnzuGOZKU%vN%8*(X7#*tRwI`+a3d{;?zomxS8$7jZ*_WJC%lnu+Yyab6UuOXE8+8JRJnJNEdFzaL#MiMR@ob$5kN7%s9`SWH"
    "aJ*RO2vpU%QF0xJlj=H#R1@nWptxAai0+ql36S^JrNbkvE(bcBx_s7i))g|ETQ?4tF?Gd=zFt=Wv--Mf_}#8!snW~328cWAT4;4$"
    "Cr6)ky-+pRF=<>ki4=9LYW${dK7CR57Hd80-r?G1P<z*{0z&H6ldNtNdDZdI@v7Uyg`;fw>b`*Jy}I*Ux&)hsy6>SA)!l|Xu<lpZ"
    "E!MGWb!y#n#8cf%F4hy$C)5j|wXSEa?v8pnOs3Ww!}70s_Hu63+rsyJy#st_*So-QUA;S^$JhHobG@E1kox)v2zS+wfpuVg3bg(8"
    "tP%aRz5u6I))z9TUeCd;y1pEHhUzPr8?3Lyz~lN_I9{r+gKuzsgMd=c);Gb{vYrv4#`+G3-0H`}$hf{2$}j5sINGcqK$2Pg1oEn%"
    "!eD>>RI07#jWMqEvq)0UJO9k<=R?&{zYw7Z>lZ^Zr~VyM)Gwpp`sEZ|&zlp*)~{s-ejQgbtXN#X1>&*w+gRjU&oa1*dZs+;ccZeZ"
    "{!>2S06EnkAz3|#^Bd|f(4zWpIDOAI{*gA;-=gIDyAUMS-{-<(KI%E&<8Sh6FkqIsK}5$J<PgL+D4~sNP(xVQU_y!p9R)X-(Yyu="
    "5;WLxa^X4;PF`H^&ELE+Xih^I$r@s~k@*dehD?fX$Rm@6BEBGFj`0mO5Y29Aq1_D~d^~T!IM^`6o<sw)H`5v>LFV2t1%~Afb4lH>"
    "goF(nD5_x(r$eM^I7N{S=g6kvHWQK!_qgzw4|qkoMm0q>I#Oh#E7>%9abu$&7s9zAnlz2P6-3^cLfMVHNpx#t0faq`<LGH)83`M!"
    "$*i$~sIiChz5LBgYU32LYMe)k#`)yb_$J938A;mExP}%re!yufc{T2!jg7l0xsh4=#KwbM;5XcOih>)@b0f2WV;jGr*Nxwg+>Cem"
    "#y2uK9@lsSviBR=OuW%}3ovcG!#DVq`Wo+%UE_TcG(P3@f(#q~<obUosqtS@H1U>&rfj07YWlmWl`NaON!m1pvYVFE!lw5a4{h4P"
    "jeEKA5H}v<#?QI&JU4zd(s+$Jnr`qFegW-hV)wJA=_w0Cn|LEiR@1+<wCOd;nk6J?=B-E`&88IHY)K}~_H?|NegF7oFYcpemi#$1"
    "hmxW>5~8~1Sm3Q@W_*5WPGA*4a}tCfHRrLlYAzy|<_6l>+(h=xolstHp2oXZo9DCQznOLQ4b4j+e!qD+9d3S?mN&2A=(2eo`801O"
    "Ve=kn8k;|ZX=d{|y50N@Q&P=0DX#e*)inPG%U8|38N{N6w|&W4v=BdRVIa_;C4|CS*i$>u!c5BMmMmJ+k^||-ErlaT6_c=~im%yH"
    "%^-P8BP?rMc&o?vEnO7XGC(ygllh`8yu-D=W!A`*XES!$vWSvfmW^DU5vi`0wN%pbAvv@#bQ#scYw^++j;f4W7`9yB!aMP-Tew>%"
    "w){i|Eq6)R@|dQ#yr7M(BFO(}Ws4f#%KM_uwwiO5Evzb9T_8oP4`sD7IC!KrgyLFbIps4V+R8Jbs<nbk4UkN1?O+i_>mUuZP9~Su"
    "IgmVRT>(jED{n@-*~$PRwKD#l+R9rqTX#eDp!HK2wzM9nxvgjDX6u(wu4?_3S(4Tp^iC`95IxfR8wIw$qQo}d@$sTf3F)0SE#wt#"
    "I^M(3W&yk9Z8m^a8>{1d+8n5=%^BX=Z5}ZEr_GN%+d|l*YKx%mwm68tXyYk7t&QLCwzjb_HES#3P`<5-T-)mDOj`@Nwe@hCK$qI4"
    ")5$j0Opb5c$WpVm?UdHWj%`ERXVlTg%jN5~&pCW+W5~6s?Fuv}+L+SY)pnDFZFgy5+dax?d&FnFfamvZ|3EvbT>yD;yA+8l+7-05"
    "T?ymZcGg%OZa0Tq-fmCYcHZqZyPe19^mcZ9e`yaRb$dLgGRkhRBw>34=i5ou-bZ2WyhqBceF3MHG^u?Zt#4n?jl8#Kbo*g4YUe)Q"
    "+<pe)dF`x+8*0A^1hwBLS^NK>TGh^4<`eC#KJ{q-lje39(9I4BoOg8?L6Op7O)EN>L;J78g{(T<$*04Y(mGfo|Dq#<PIhF&cytG2"
    "=2jgA!1|6Ns_H0#>u(*EP`vD@C(jPXMQ?SC2YuPWRC#yDB$&i>OognngJXwh9rIbd+VRFn>tcisbu4Aiy<-*a=vW8A;SOFKJ2sP3"
    "2fJ1s9E++u7-i}>Oqz}(^t|IJS2Aa-?D(1nI<CRFw}Xk(k2`ob!p)Aybhv{_neL8f5bx`F3F9*ze?chdBm_ElG8H$yla0Z)PFu|L"
    "=;S|?c--lXDQTUouf5aB%BE+X9y|;>*)o)NdLuBd(^o*dzv=Yj8Q<v-yKg%KQ5oII-7&k9w_eFQ!<ppljDS^TXAIeQjv=egbO;SP"
    "bNJsFI&&$mGmrc`3!tv+97~GMN>1Gr(%DCX&SB0^;WUq2Iv3I5&Lt%8Ttn`iYss{819^9D<YPV{b>}8p(7A;l>nQ0u&k}Wh&FL0d"
    "c0T8}f2gF(mZ-~#EW3O;A4IaQ2u@?jyDObsyD~VRLr1%ENzqlxse?kg#*?6{pYszq%_5hs`E<DJO_F!5B=@dW6x;P4pSzBa*+7T7"
    "He%ZDE=I~^UHd4m>jX@8b$!dKkFKAA?Ojhu*!3sTcmWG%$Ezr8yahAv<DE!7-iP*$XDYaMd_0V1jL)Xz@ug%oz8>P4<9qq^@qP5~"
    "_(=>#jh{^Q<7e|F7Qu7!c#b6N$1ms8*YfFGMo#~b?u_3(atTJR#*aTpy78w-HlBm-j`82q(($(`VLbQvi}Alx(|BgR-sx6RRyP}>"
    "?oiH;A-C>yC{wyQu6@|eV(ls2ZT#mgy=;fOCy`4xV`ekEd5dO#_j2agyVsFt_g0d3Gx2u5n>V|B+<lTmlkRg!INyB*;)3q)VHwzc"
    "hn{vnAlL5a5V&_UczLcz0NK1AGZOY#k+#R5vU|d4K@ab6-O|JBa7s@NRrd^Y%RE}qvyfyx%gCu`Isc7F&sr8I_HcY`(DM=f+q0K6"
    "J)e@G=NOdzJ)hJ5p0niAbD5v8hk5SEo;xsG+w+J#dtQ;em;ILWy)s(b%bVPWd(B|<PcQFB@9cGjd2_Eno#`D#J9=Z-EA7qVOg%;P"
    "4p2ewWZp;A%ez01_VSKNQSTmF)_VY!fAk)NKBxBx!Y1@y1ZjF%VdUF;jZAu<Vc+@QfB3Im`V3)wtIr7b%lgb=ncBzlN!LDyks@oP"
    "7xx80w5E@}=Gwk&rj`0~fx5m5IBNP@p+MhwcpvTShVOrUeRy5h$M5{lzB#aU>|2gd>e~!WR^MLU4$^m=_pkR|<UfPydj^j({;vVM"
    "+5G|pPVCn}71!?pMOMEL^L+i0@JjEGg1e%BG|Y|r88TVcU(4I#`WG@v-oFU4SN*FY^6%dQQDHytwe{~m2`5qiDa3a5e~u-U{a-`#"
    "L;p>f9qi}-{<zTpoW1G(e;|_g|3?J_{QozL2P6>xI-rKGaDW8_fdg)k%p3?|{pdg_92*AWIPe_EhfF!Zu*0i?9z?wwm<-R&1M_In"
    "0DJgP2Uz2HZ(tpYj}L64HwN}l!vNEQPY0M**fek!GV=lM){ueg5Lyk~g?9M>(>Xqa1|%J1wbIf-OK5Bd`4#64I*ru(LnIjFSG-`5"
    "cTT$x>fzxu$Ul1AApb|qo<ZKXAsZ~FZG+V;nH%IkyD=GLAM>BV#Tex?xRU>zXmB&{<{#VwyIX@F;Zw`OUFcsn$ZP92gUr{g8$3pB"
    "gC}X>;CcR6l))?fhbV(zLs~X?3-s3DBM5g6K8ERnLFV8BheWVHJtRilf+00DokJR`9AaF)c1X|0e<*@W<9KV>P%{jhhFZAPPdkSO"
    "Fq}E`CT$&h4=(DV^$6QLv>T>QLwlflK6C&v$A%7phKA0tFlgx9NF6g?RYSZjDtzcMG~0(>z<j~bYq<P0Y=G1+n3{4?539J-hArWk"
    "GwcGPZkXBY^}~sL<>4fl$cFRaUOmjv-uJ`h5Ih^^$Tw%0|7s&-cmnKZ4X=fv!7vYg8s5j9ILx^9&S9o_w8K}BymI(!{GXz$4yf{c"
    "qdpJPT>=J(*r=c)cDGK4Iy*Ld)@E%wrMslNq@^WAy5rK_(xC|cwizoof9L-3-uw0a?icU-#5w1AwD)lj@=K3j@!r{wf#>-0c!b5<"
    "A0vqQ?C~c66&?f9uKxHxmN77%f?H?|i|r3%aok5^#JZJ@6>&3-RaoY}F(j&bjDbw>G+qG^f$>Hp@Qrt{c$6`SZwrl$c<Oh?M_Dq-"
    "_zVe*&(kl)2q&i*-=NjTcc|R>A&Vp%<7GW=?8DNf#-S|rgK-@1H#UxE)e>VcMGqM#^O~c^8PGm3enIz*v#}!pGQS#Euyn9-0~H!~"
    "0QX>wG}~%psD1rnJjOHj8NXx0Xk!eB`;9+hST~tMYfNA^>6pmVxQQzIMw4k+vY2I$m>?VR)?^h+4V$cEgR>@^S@CBRn4MQmuJW8n"
    "lUuA{VRDabOrSW^Zej`Ey@?}>eKCOt_rL@`M4X8)Pd73_cx1Xs94q*mq!XDSZtrOV=F3(S1VmPvRIubNlN#96CP3AmHW^^)pG?L8"
    "Q#Sd+vN5K}2Hi1LWYxu{>a6^y=`0rMH=WHh^i1dQYYEc@EM{)Hh^$PP!L2qmU@>>oHT1z09qu#Joh+Ycx|^k@nC_>)O^=eD=~?D~"
    "Ouq$m-t;n<<EB^0#`JrvLY_F!^hYu>1z#@J^Z})tJ|YEEOENJ<2jyVuM0%#~KvI~(R$gQp46Df$bo1M$h&InPjUhSHB-&w`fxR+m"
    "wP_CK%OH?rTF+B=nIezeW!lDamZl&kzcvL<SltvOlfCI@#6?a2WqxQ14%|jFFyDO4<XA4lOpRsC%`{nOubD23m7A>~f3t1ysmyj#"
    "h}kZ9<Ys4CZNAx6^ay5mSUth)F3*cH`-u&G&43)vGy^?qhM6(X*<c2RD+4nJM4-)Fc>OCgZ;~{F+{y1|;k4fj0XQ`?#EhSqC6S0("
    "CMlWakf~WQrZJfQZPvzO2hBP$*UegM%tmRA*%;k3`;88n0R!i2jt8aQT!JOenJchFfw>0jIGSs-gtGY}k}_XTd(0sX)?<z+d#L$#"
    "nrXhDr=2qYh9zd3pJ6qB^Yg6ov-u^~eQkc3=Q){w&mtY>*H~KH9C*sN=C{b){2>klq=lb3AmfM4jY-4Y7R`&S&3(|qFpbCQxjE=b"
    "=26%*1;3bzg<$JFF-J7n!MuZ>nGdmqp85Y+%ESC`UiR5S9CzMAiOenLvvijQupdh-mLte%v6|N$wph;^q849)dtz~cPo`R2=Nb7H"
    "cX-ZXi(gnG&;o<xS_|C&^A<sD7Hbi~^KMzhvhueU={&2>qJX6uEP#?bZBfZudo2*m+hsApYR(qpJpF^kBrBh^_z2kpOA!_ivsB_$"
    "^DNa_A>MK!=xUa$dBce1F4lTzX~cSFmZw;BkL7vTkCqTs`PCAymcHc=ymqA};Dbvn&3Lw&B>;=Xmd+6MvGib>$Ci-M%d<p^rqME<"
    ")sI?cu(FFK{Ekq|8r~Xc+0KR~mI$N%V2K!As^vJVxm&)Y2Fw5PB7e(2SVqedBi$4$0EAPl(0Qd<K^^A0l`>D?Zlyt`R$4U63c;cI"
    "R{E^)(rP_l+GDkWwR^2Vd-k=$-Sx8CMx8*}t+qNyR#r%cm0F#lCaVkJlUiM7sa7lCxZ|zv@^n$FpLo`Mt6x~M-O7setYGU;vGPR3"
    "-^w3zu`C&8mCh1sR{1P{+o}kQidpw3t6G*zu>zh~-wLlzpVb)WDO*jl)^e-gdE=<nC*GWE^*7H_w+6M*#~NHq8EaY4%&n1V-)udN"
    "*ZNq`q#o<JY&c@Qgk=J)SMVG?YdEA&tk?1~Gi&f>#jUrn)I#gMEOpcR2yf4@KFN}AtbgDfN9)I+npy+LyUyC0xAa>(vDJNRXRh99"
    "?ap8QY3;${nbtn6WN94$Q^-1yr}tS0^VCr55EeOa{S@Pabp&YB)_|M0TgS3quys6Zd03~i=zrFkEb+=ZpEYh-m+|b=))lOB*Seae"
    "&RN&-(yy&S^NP1_B_nI(Ln5sqPUd4hgo|bU8qiN`_-4h{{{uDC`gcD1uk|OE-)8+c?XZSc;c1&Gw8I9ViMckQj~ud*!JG<RvYEyj"
    "<~FmSg=3@5Iz2WzeC#KiWi()8NPpWvAL1{YJvb*DpuBu-4zc7ao0F`lWOI&{kJ`XK_OiJ`oi^8Kwasm^vH_x^)W%e}xfP3R*f_GP"
    "z{ZocuG@G+F~P<kz(t!t7MWrb#B)MzK(vpyi6A2zWSk>yz!nR)No27PHs~a6vPr=vPq@Ai>uYI`4MNEdHhsbk`|*cu#>v*^SJJcj"
    "3ltg~{I@B#kkZ;}3kFZ7tsE<_wN>V+t8CRt&sIygQX3NsgcD0yc9ZQ&p8C{w4J%mNZs56*wt%)jvfaWGM{Gd|nXuhKJ8Tg@Ic*DO"
    "$PU|sBxidH?KGy(p<NWNxrB+UIOH9yc+672+rp3j!Pb%P*`fz<vJF7~(>9D}ys*VT)3QYu+GU%JU0$-Zxh+WNzP3fAWLw7bezk39"
    "c@<k&FFm$nyz{9oP+r=Iytvv)1FK=D$Ttn_kO<#kH<v|6?3S>?7rUjb^4<>e31xPhS$4V|GPap^`)REmvXtN3on`fQJ3!G5>;S<m"
    "v3tmJk#>O0Ua~{vbixj@pI_{dD&Aw~!&9%?1@c`DyAYPtunT9EnRd^3{y%m|x16y<S7`_8)KNPOzPIekSZ1SL9jhI(Yv%bQcIfp("
    "?Rr_S!LFaT>evkkmyNK@D!bQwVW%CaU`}?wQMet#%m#M<u>6Gm6w<UuthCQwkp%WCn3={3XY66^th3i7N&C5I^GVlU4}On5JW+e("
    "=}y=q;oW7w8`O3C{j3#X4{lPC{Y_SFvj2gli|v78IB$QO)x7K<u+m3+W1jD3Z^csD_Vy5Luy<fBLwjJU7TUW*^Uof+fp6`7$i*Jx"
    "n!bHF%cj^zgPv}mgui5;!Kyp#GkMk_`+WQ*`vP8k+`f=!ZLlw6{TBOj-mYk0!FeV2m3-@hy?_rMv9IFA>Gm}|_me$_?%DQDwAQ|r"
    "#T)E#BjfBlc=4G1EBu=Q7Cmc^B*QfOH>@#Y51N6C{jVf#|2rAjzb83+;plGvnWP;6w)~%i6ibCWNRx_#45%j#vb@*IL6tNerjw+@"
    "9CCG7K)Mc#Dav6P?QsAKceBH4%)nuH*h&Ttd$AG;x04Qsso3E-Zmz>A1l%0X3KyNn4_w4Hm(Z?|h{H{^yIA%!+Cwb+1@n(_97}vV"
    "A=K&MPMaKjNX;P-$3jAJhr=@#wRA|KJcm^50`BIBLjg<@hawtwfNnyQLk-?3hYs56(8E)W9H6^)$N@r59uEJ4Ddi|eN{+HL%Ta|D"
    "*Ezy1Dsh}cI~@_7igsK@nvR=D(s3tUbv#6_j>l=O<4MwWgc-it@dAq<afC`?yW=eu8Fsu&;*Q7{);XHdh@&mbJaR<NXR)IvFVArF"
    "Lp;tg7(0WUf6Ot46dhC0UeXcA0<?0(dL5fc)e)%IDUKbq(GjNYYDZ-IogCrFopk(_S>X7IXB=_-hs8ylrqC8AAcvcsfIwO31RKlC"
    "X%=|aPP56?Nt=1VX)Y_=b(+U(nw;kIY9*%yynm(>#^@}kMXZ?Sw3wCBopf1V+ex3UJ1wUxPAiy`onYq-I2o|W6{l6C?z91ICs{b{"
    "L)%Y^PH@RWoeogG6C|xNoFHW6gm}BtBT{oRBM~QCG*^;#@<Q_=WhY+}ck&|xCx6=M6otK?v+Sf(K7Dd3qFARUR(|KyjlGA+$Z3K_"
    "-#ft>`p@Y<5_d*0+gTpTIA_q34V<;9*coEA7o8VjLZ8LvIj;uT(0MDkht7Lwt+Nr!89Se3sb$XJ!Ps;@&r1!QuhJIh+obONm?g>C"
    "3K}ZTj@0Sw&SIm^&|qBb3`X30=Q!aJlIglLWMRgf%XnAClc_xa`4bhOLY^#Tg+))6vBb_NYgysmlO5>So<I_1<OwoGYoA<Ut!+>4"
    "vP$U_@a-Nw3Bp7C1jA+flRQ?Fc+x=UpA4{+){}9T`uJo*xc>)$37&iu9t8Huh|5%-I@Lvr6%t$&Sk%i!m9Dv{QN9a${}h)+kXLY7"
    "fo{=d6S_s0o#+-_j96;6%W+oAbNLopUM>(fF?2x=^o+|7w8sUI*_ken(fhf;KHlu&$Lfb&!dQHcOC&E*a1n|}xx}*kEte$Z4_ts`"
    "406d~l?^VXw8;fxdv-4HQ2bqb01R+>#natfhQOe3873>22~v0Yowm8WCu>(CbyroYbkznTz*Pq`i+R^l*DYk_`Zen;b_Flvs_Rjf"
    "SnK*Nop8Ov(|uiU(<|2pU?sXDGiK<D4B><;Xo;P!Zt$O70WtpU8Vru5E41vIT!G)pcZD9zZPyO|TEexDrRrS!p>pa9nI0`yux}Q)"
    "0`9cO^&=U%V)zts6N5aj8&pItxhb)dt{cMP5^mF3BhyV2BdnV?8M)1)PPc{h*bN@X7dJgx?Y0WI1-I46le?`WQ@8b$>$VA~Z#O(f"
    "jc(hJKX%(g3U2$c=QmXCb^_C&nY6hf>M-Jloce!mw^%I1?MLWkx!u9o?}jn-s+%j=>uw<0uXjUe|Bzb*tSh%zmbG_FV7UsnR94e>"
    "%Y+f-R?bSHZtbi&>ej(qU%T}}Bg<`=b!FW~SazA)m<WB9=k}Vz{&IWEb7#7}gSw0xqHjrVpMYv{13mS<+h^M7j-c3xJF#fBJ1kpE"
    "cQG1umjEQhU6Q50cb8_dS?=<r=&nE_?n)%*u1vGsr&FT)49p`FoaByROTGIdGH};rDGm1}yj;<J6=}F{AT4(YE^l{-NZDg|BjBCf"
    "k5Rt+X_j<wKP#NON=ojx=%zdH1Yfzsb&qxbg{OA9Be*HyZpn+J+-+HTy}J|1yE~J%yDO==yHT9G4~e;hgX<oKWl{K!#&;}EDGuw>"
    "aKs#}FJX;2?zQCQUWb*ypNhL9=-T1_1}?fgaPMEce;{oS=!UKG0A%K<hYT5b$npt)4@2<%JhssZkHakb*y9Mj@;HSD&Ep0yDfPI="
    "tB!g+Vwn>juDrt7BZc?ndw~8V<$<AKy$AZ(JswqL<bh{i#G`}7M?Bs@ZrcL^DnpMCET`r12Lc5i|FUF?=M-L<<0-=mt38!i%+_-n"
    "uM72@&T_jvwMfnra4j>>r35M_i^hBI!UV*Otv%1Phmq$sgxNjs@G5c72do$4`3r|U^fcuo6P}i=9P8=ADhoYb*`UHRnD@4NhKNuw"
    "c}8%<3s0b)rg=USq5UeJF<cPh87m^L{m3&;L_}5K8PDRDo(ZfQ;hDsuW1eZeu-`L-la_iS?%?E^i=3_}fT>G83z-5vix9r_EN0Uk"
    "o}~z=cvg^-XBG3$p2%ocdbVJ$oo6ib>;YrTvzN~|d5+UQPbl;xd49ye<%uh>#Pc&5d47Qt<^{yk5-)KQ^^&F&Ug(s+@q!}SFJ9AV"
    "(o3Cp-}FK-&)#bmDS2s;trw_2^S$Phh}UA$_F9UCdbHe2U%1c^M_7*)TUhpy*KX4H+K;sdDcK9agPC5(d0w*DIZE)lfTfq{vlo1="
    "ue_j*V&!#%XZm{GWaFn^4@lF?j1GDs3hCtzMvGT4?eT&N=4P)Hit@@LNv}fE^=e1^4ecXL3a`JZ*y}TkE%N%8-g+aTb<<mfq`k$+"
    "z*~+)ywx#13r!32OKHD15E7c+Yrw|vUWY&Jy_t->(J_R1Lw;M|8>#0R-n&TAdmo8<AEZUzhv^&dqtxPkjKzQOK1q|_0Nt5-pJwGm"
    "Z^Q&Lyw9?No;PxXpS-^#C2u6!yf4rPZy4l@y|3cOZ;`V15BQbaSa}C0ahEoD-=kh{bDHWMj-N;%N$)gl2j!PV-o@CUhKju*eZ9jQ"
    "Vk(y2U#QqemehO{DB1^N=03<vjQBuVPt9izulder5sCUNBN3mK$V2(8CKaD`G}8webRYP*cYStKzRy0M^Scl5)cbtEQ}#JdpM9X|"
    "`nAtlit#ze3ln?*GrsJDWad{skLi$)35$vQAoNx56D*v9Ke*5*hPL=5(+!_2>|aQ;d@5Pq%m-AzH$H7xI*2w5kdx2v^sUc-q~wb}"
    ">zJ<$ZShs0o4!Z_SNN*YHQ%|w?fWjGUwrjQ-Pe$YeK(M%?@p5R-A7k_50kDha!bC)X^-y-vi3bg!M@*-w(lhp_q~qq8~DCY_k15g"
    "<kJ`OUS7V|JnfOMEl$MO0m}Bi;5;e%KB4)(UL^4KVZPuC4H(~Wv}7DE6%CiS(zgH;m9)#ZiXQnkkgRVL&GALPe~~XdxGBEKxM%wQ"
    "j#B|=%l9)_MSjpUDDV@bHGUw(>-Z^RVmht%)1n!EbE(b`NG3BsL}PaQEh8g8eU^Cbw-Q<heukvrhpb|x-&Sl43F#z1xNIx@4#3Uw"
    "L${mgcLW<8r|<kulbqjGI_!6YcKE?Fdg^CRDt-ts#QHs<U_YdD6#byOz0?naN&EePB8m2kAPv75%J5610Y4xnANjq2*q|TMwtM`t"
    "SZ;$~HZMKx2gbjxUmo;R{R&CluZRr&O6Z0kGC+I$1SIX(M4SEE&^mA|<aD$BCP?0Y3YrA%^Oq(ue+{(hr0uVXWm@>wp*a7gB=BEF"
    "8~wN7ne>Nu=j0E=P~dMwy8cILk3ZnJv;5Dp>IwgES#;R{I-T>sgHF!>A+7c|AyI!zs`Iy}Z~Psxtuq<<gMe|=A6A-yzZWU^`_p&+"
    "pc-rXgHkfzU&w9oN6y35Kc02F{1Zsu|2bGH{wdfWfnsU@7bNbVN9z6+WZ_?fhOl3Te-G{UN7(F&Kd`%b{%=@Z)gRd1VgLW}!vFdI"
    "MmPL_$DaOw(qVrHG6V;pkMIZpwYxlEDlhppK%B*k10-1XWPl_)M+Hdn&szeddBJZ1GCa>eK#n2<ke`waP-L0?0je}FU<Nq^%%s5p"
    "O==C8P1^&YI4~HnjHCnBqiv?m0Xs<~06ky8K{O+}7jTFU2VAD90l=ySSdwyp6~3S1I~?1^pe13yWVCebn?d3MB_tovfcX~8cVT@$"
    "jx&UYY8L^c<Q_0aHv&G8MxYodDS^_kiUL&-GYp(X@_|suo)@S~Qv+9!QQ$h-76=CM`oQfh*BAH|sRte>u|UW+JPAak-Y5`~k>3R3"
    "?H>xfgFSx65)-Nnv|@#S0_{mW(3M02y@kgMBB{V&k`4?L&V*BOU<|DYOr-Ka3`<gh*)%_}oTn}e1fY`x>tF&0HegXR%V-3)(we|t"
    "k_&{O!@j_G<QNDG*(vaE91C4r5d50_AZaLH1Syh25KNdLAV%H?&7riQd88CHpT&xU7E*GMF0BvJ6K=Mgeho6Do}hKu9N_ScLC7GT"
    "3ql+$GUy0t1f3-5AZVRN2VJD|L6>QB&@JZFAZYVR27%Z&7-T_)K@Ke98RSY4LGEN7<bildP!OF9iXio%cwoMQQpq9+Q1Q_qps|AT"
    "agI>kZwRVmjV(b9_)*-Apg!R_4$zFCVVooUw!1;&IKN+UY9Giw2nbfopugywU}EXf;HfNnHyD5Ot6(Xfvo%<e4hK)8dBHPSPBs{B"
    "fI+YhwFb|J>mR&?#p;6fc=}i{{$TJriVWU}KNyS%dUf!2q&I_iu*S{cA6cn47|B7iV4&_62ZOoi9t_p8-N67)cLi6{<zPt41S2oE"
    "BY2DrM1tS5@~U7ck?aT&6@I9&)b0=@NsfgqhtCrNKkr7!0f?uCAT44Pg7m^b$oKRh1dqg-ke^ueVTcJLTp>1;7~&2#R)_~Cgs*By"
    "EIkTAkqDy@U>R*f${@uNQcIE{%_JUzY)yMeA4P;fmpBB@_lJ;A^zbPxJBg>tn3&Fd<0-0O%zg^nYQfV*wCU**e6K=VP4!Rrv1;N|"
    "kTrXso?+3Fr<eHIPfu@=##1EQ2cJHm{Z9j#+nxgLJoq$~WfPzFvUucEK-68Iex$2Uk(Fo*6{U@#GGr2pUvdZqDq<p3hkg!SgNE>F"
    "UFZ=~4n0n}q2EFsH}o=#<%eFO{h>F=EA%#f3BAwaMxj4ZL@1p5zEBg=3$=u+5em}exlpi$=Y%?tY^XEM3H2bA&;ZH_eM-ASBdIVn"
    "mc9v1B!$ovk_*kG!=aTdL80IloDFS(Hh*X*RfqPGb?7i<gpSh6(EpgS@iy6qiP6(ANW=UZwh%bMuqAXn41mUO!Zy&1Fx>h}VF;sm"
    "gh2;)O4vzS8HU)VUD#!k33~wNB+P=9yTa_LGR&E_hPh&?8}{;|mM~xXBP@_q!oo-p7Dd`&&*)xQJWst9h7vWpVF;Uqy`;@yS=gco"
    "O+Xf5^>jU~1=GOPxQ4x<wPC-~k6|#*Uxxk7Dks9e(Asd|Q47Q6C@@@u=7wvt#?)|}vPk$+UU@lu1<RO(uc0g9cxF|?H<5BU6hp!f"
    "k#YEO`X&4nrh&m63CBhKIUI^@;f|Ca?#WY&!UJhhcoZ6*;X~oM^dP*D#==X$ZwYUq+2P$RYZv|-i~Sw`H>|n{<O!`Kkf9Wd0PMv("
    "LW`wzB2dufW5hxlh|nj|2t#~tVzK)Xn=x=k>?fHBnCp)s;NSR1fCT<2;sz9TBW^QCML;a<UBn~$5Mf3)BJ2<niEt7AgfGpAc*>%Q"
    "5fDWFIU*Kw2p?oefL&J~kw%RXFR)E6S{?{h5p^u<7SYVp_C|E@G_i<YQi(v!+caXBRz|!-17pW767SuLNGRZiMQYHJ$hqK_MdG?`"
    "iqvC?(8v`aZ$uiBR3x~&9g*8ud`ILCpui)cd0HHKP`D?&?OBnCJ8g)(%_>(TA%pNB5}<<INMo{zg#18sq&Yo}gnWEeqzwf}0@2kN"
    "=}1Q-pP=wZq#MurJ<=2Dn@C^U90{V+naB{@7a2ygBjcDmBk?$NM<&zuNT5=VM!sOl6_FqfxJL?bBt+4+Mxw^h%SfnWhe!61O5^|*"
    "kD?(=bu$v={B4oHvtnZ;lrf7U|H2R8p*|Beg`}gTXkU~ZZH`hFE|^R8QA=q@)Cz#&)}R5LZxFSKG^4hVWE5;8)u^w@Ch7<!M*#wU"
    "Eef`DY7|)R5mD&3o1-28x*KIix1(&ZffLX4k3xPnHOiOLqaZ0378OHQQRy@{3M0{PQE-c#qDokCS`_fJE21h{^JNqe0s2u5q!ZPK"
    "{w%5+=&>k3kfowP+31QI=T!|+@1SZO^*fnF!6o`W>QB5`QUB1gXc06i`X^eRCZo}1&WKjS6BG@#>c!Cr7dA%g@zi(Gt5{1X8W5_3"
    "(Q8>+F?uttjYgQ*B6=^)jXsE<iT;{3hNBOIsU8hw_{iv^thFrqIRCOF`UGp<jfT=;aP&C}j)vj1H5v)D8POL>KN?wG-Dq^ei=v?e"
    "svdn``0LQXPmi{tCDG0#9qmRlqrK65$T>QIWTPX|qG?Zb9IcLyrv=f8h!sZXQg<|PkjtXGXlisn9ghZ5Up4wal7EJb#Kvc`B=QVA"
    "dYxzLwCvezv<39fvn3S#Yz0+6LrC}5Ggx{m&y2|8*-`rO*=aPq#8J<1a#GKJ23Y=?BTLSBhETTZvnZB4_YCYd!Lwxg@(iMS8qW&p"
    "_Ol8~epW|cJ!@rkr)MCM%RlR-ThE5^<LI*AJo`vHpZ!fYVx*8Uk5MM?7&X$3QHN||j3(WV(V^rRs9D~NS;kVPF$Q!jW<7#PF<Z$h"
    "2IJOmF#sjah&hJ)9D~!+iusOAV=j_T%r&&@lpX_=g&@Y9FZ>;2!zveIoX9A~jYVF>xYME-^g1!ff*guTq`;U|a*RpG0+7vnVn8pi"
    "iveYFT@27+$uYgOCk9-7?U-?BYsP>wIT`bbtYiKKFDw?CY}K(U^gb5ysLrt%(h6g>=w<9&njQ-^w%7%v6T6r?W0#U;EMD`av8zBv"
    "k6i<#U+e}ljD?4`ICeW}#_l4?*spO7W51zSu|R9iiT#CTzKVq_wm8;}<!8luL*_EpkHcof2C&A)*g!t?KK3c~#bWr_8XL~)rm@NN"
    "HWnS|wb&PA6bp{h`PgbQjcq0E*mgP`3k-8+>=;SJ{zm6xKap|lUo;kr{xl^{i}u9Lr7v;wXigkbI1Azc@+gY?in`(;uvi#(if+W6"
    "rk8OSNHY%kw76@e8wVl&;kY|IwJh!)Z@e0ZSM+Wi)c9A#JtF@&6PAdG^JVczafn8C$0Z@}7MILt?Bh~cW_es1Z`v6L@1!-Zm^b|!"
    "SI$4IkE;Z~K_?ElncBE25iZ>uS4)4z!J^+ASI-X(;<{M0Ij)Ch$3Zt!EUuT9#r5%=&vC#atciP1N^yVC;yB39WyGVCof9uXH{wCF"
    "@r<8NOXBB}bo^498NU*3H95y0#P?y6jX#5Sj`qY~pw;m}Qh3MX4LcMMx?H>oEsi&5k$`xlY1HB&&-h)u8(%h#NBmMc9@2fT@dYFw"
    "58<fzMly^CtoTa&J2Hqze-RS@4{0Y%p{WUCB$fbs+%7?l<P&C-bb=0vBrHS&;yz&sDJK}9Z6@P{ZL~gNH>T151t-AiP56#>BwWWv"
    "w@5wV9@<Z2kzhvp2{yDR!H$#?oNy3lnvvjwX*X;aK>HFxXkG%4*$EL8laPvoX4B?`T<in!?L`TVbUmS!?j#^b`AtFx*gFYONYqdG"
    "9mo9>`~O3i6A2AKv89Q!q@AcrN{QeIBu>Y|nV8lj{ltZ6@N*X>E+hZM<t#Fph~i<|iQB0)aW|Ii1Aj6R%wg$7Aj%U@L996uG|(N1"
    "KhcpyGvNe4HG_%HFv=2LX?~(V<tIiU7@wF(#}lFNV4PS$hKT|SNqk3%iO4?9NklBlEeR@5N$8<+lA!l-BT0#;{+l$NP9>ojky+9r"
    "+K{AAkx8rReiD!}pOf~|p(G^mo087byCg7&?2~SgNYWj&hvb=L#=I=amKG%8c5Y4brwd6iUmcR*z9c=T!lYc%NUEnJNhtlGois{6"
    "Cn4&*;5m}fkDklZkIxZr4tqX})Su5K{paiH=jWS9?>T(<@#ior4n99an$ORZ;qzOh`}`isJvXMa&n;->b6affO!Cj&vF<5pJTJsD"
    "xJJg$>*)G(VCLPP_h5@bdinehT97OTKu9vex?hsv10_$R6Umw+lB`A2$qPs?c?B6HBPKO9c@O=P{51eX$;Tm~k&I$u8OcA;g=BkH"
    "yq)Yo1IZpFn(TwZLCFA~D<>yGMKd{rZYJj<rI`$|v1FV;eey8fNCv6k&t#CE&LjiKvkcGm_bKpCno?vbIR(Q(N{R;EOqm1eoRkG*"
    "owATDQZU;6o3fGwDQi#!C1nGtq#Q%tvy?OFdQ&d5oIwgw6q+eNve<?c^bBe#Kaqb5@GtLDaQmO6*s{28iZj`ypj<#u3IL;jqy(|d"
    "!;~;Ol!9SHDkXuQrzFzmlr)~&mx7_=Y)UT6>7|t5cdDSsn^K2$$d!eqw9v;C5ZT94dI6$Lfz;>rlyR)XA3B@zk(yKfVpZjoe<?jx"
    "9N4^6q|3rm)loYsRf}e(&ZGZQm#}zf>PnuqK6M@Gq;5wtI2FwM{?xs+I`sh0wo8S<)sl)ba!XTBu-4&J2yrB&o+p!3m|xzhfZ(a5"
    "{>ajLsrOjhB=tV(LZm*XwW*dY{%0z{R_duvfXJl+I4P0p!_&M|!znm5hE)WqAlq(DO@Vw)Y6jg(&7+N}#VofswTeYdQUOx+NbO*a"
    "kkkP>oC+?${M7&9bU)#AVNLy$2KBpBX$o{K4dV0D(&o_OG#%X0G@!dFZ4u8bO<P7Y(^k@dX=_O~4G6~mG)VKPrR^l0w1fDAX-DW("
    "8anfqv~%<%4g4;(wC~9%%@oa^tkY0H&@j!LUZn-HL}was!)ZWBSEfOL#WXFIr4FRMB+WFS3x7?6S!kA4$<oGYwKz~C%UnupCBrme"
    "KYh~x9NL>U4199h2MS61MEdD~P^W9L+NpGi27H^og%+nH^-!69lvLA?lV&>n%-r;gv^M=JMW){;|8y%f6mv*V;yDY`(|DF*dOEMj"
    "NiXMfkJA4Te*DAwCo-Vinw2q=6*DuI0PvWxmc<Wb0AX+?<2+b3u;)iIEO^>~8SYSo&%kZ?Gb2X$k;}SAG7t~jkkQ1m-7-G$)!d9f"
    "c*X7)kk_hxp}^udUd$kk7XV?Fz0jjgFV@i27eFyIz1U0PFZMw$<pl@<?k_I0vh@o{TjjsFPg`CfH6r-}il7lMyrA;&;wjH;ei28~"
    "FXBo0MJj2&$VMwdgBN({1<Z-G7ZA8y^J19AonQQq`d=VB=%1+!LpF0JNoLL?@k}sSi!zs!U*>9hkcoKo+{}G+Kl3#5xS24xlro`3"
    "vo#ZjplYTu-O4njbD0oH_&yWa$Qzk4yk<^j8n1TDOeeQYyfiYINJ;L_e9Ph&UrO@&vX^sMG43U*jV*e)fK?yA+>Q(LawmvwFL%K{"
    "e0i95y*$g(MK7<B$V;TX+Fu%D!hw}7Uiz@&%a>s+b?YU7YbGz#g&&1HW6sMCI{mU21yx_ZVN2bYzq90(mk^j+0yA7QO9D-bR%e08"
    "awtog<$|-2Yfa0V&Qn)rX;Ev|e5gESErPL|rN?snvh>L|YduQmWF6qCkFw4Qk8lxte@}W@h>PlFJ-~WfR{LL;2dn*-<tJPpjP*~k"
    "3fTIDtOSb5f_i%vz{!`gN-$H(v&6HiS@K9$4V}yCL_@bRE$bbbXQ8&!hb$x+owJZR*p?0Yvvam6YxQJ90$3v(S;WWL&_%Y)-bEX;"
    "50FXrNgB;Q&+@t17if0&Et-@45SY$vSO`b5;V-IX`|^fe*+D=xXNS=K><D_29S<SV>|}bEok1tFvynZ^Mju?6jl5J>HX^dwRg{xm"
    "PlvNxsW7{X7H9X8LiQlZWxu8!+2DHVWq*PcS2lR|TeJTo^&By>$Wf%MoM}{-1C_c3Ip~__=YXAEl>_GU?wpla2lhs5&IXoI&%tX}"
    "lJgad{F`%}{BusxgPcof=${jF@D#nu`5CgWITo}!2T_gC92*MDfskHwjy+Ec%RyAuGslw>bG*qrCkVSC{GX5m%w-P9+q-ixQk=*^"
    "sv;+s<Z{ZWKBtCCbKp}2=5*pQ%NfCWj$`=90fBXG&L6yNYYs55A9BU%r(8vtXt~00OzuLc3Fa<gb>H0Ote&2`g6H<+u4L8Yxxj?C"
    "<-&#X&qX$TO71q{9zb}x=EA(t&jl@baW06d=W-F08p;J`NGlil*oNFlR@$5kK{MmrDr(EEp^4lEo_;PDYV<m}UA(v@Z;J4PSY<E|"
    "lEh+ph~!u1sk7v=JRMTZTf!3Ed2rsO^YBw2@*r4Xl6PA8ah2Enop+6t^MLiZk_SA`?mRcvk;+3!5v9BsTAi1K2H>Al9%=#pkq5E!"
    "@AFWNWm_ItU1@oPthgfY18ZE*`-jx?{v+jlBJF%skou61;KfKj(rah()gX?YkF<zMzCP<o<QvlJ{0*d+k3VjbkE#&6^5HHz=AVX4"
    "RQ?&-n2%}(mH8mTIptfR(p0`T&#2Fb>U(Z}3~)mENcjimzhs@pd;!b-n~x61DIX@EX?{Np@BA^=$j*oF=b!&x`0<&iEhvyh4Tl0X"
    "{`q==I`2#<n8|a(3&1fGDbOan0uYD}6)a?xKMT++)fS+)RW8s+1iZiin8pGK!1WgxvgF(XKqd|ptRwRRoONr#E@*cZz$BbmaFBWm"
    "4v|s8QQA>}8Uv>bzGLxw1y|U>qyRELUlm-33Vy*2vM9KNhJ15I0mKv+6qwSd0vi@vUf>8B(gG(|Ni7gQlLg4=^b`c(u_!=LCa)j{"
    "9Y6v8aaut-tuDwUy#ic+y@GP#2FOb#7qkE>UH}9>7xcjODd@wQ4B<@1=t042;n_@*Lcy=XHSfs?#W;5qN}!=4^XWoW6x%AqTjo?K"
    "tT9nIkJZl?E@rX+73$H(LJ(yu3pWW@?qspx!o95jXW@R<TwI6}QTc@jz-uY|n)C|cFBcxAp9+tmfJNbVn7N1sXn|oNlIn{K!5h{o"
    "1k2K)(2FH=3M1i376OasT8P41X@x0}$S-`s3O<FkkliS3WR3p99vUlz54x~$0-|??s2kv32=6Vk2vVMFisUe&6lu_85!m&sicrFF"
    "aS=#%zZ4nr?8YJl<E9ni-lP`6lQ$`X*ZigE5Unpd$rAr70`5Vv2<3h(iU4_7S9F)<sR&WUyrM@GUSvvkMZj__EOH=05el!qE%L^M"
    "FHDc30Fo>UMGGh0B7_+til7&FzX-5MwW2~6|D~v!mE()*SzNBD4LIK-cy9hhgDifu2nO3^5wzLQ6d@jcv*-`>8b$v=ho%^GZ_#2&"
    "R<bRYVzGi^kOvcs<#@}KVnr6aSggb%>xwactSMGy4l71ABe~+4!r57@I9iM#^0Z<|y6q`OP;E)^A`%oYCFx>)+E^@%GZo{0eJS3?"
    "vJZ>*k!$hSq+5KL_7ua0PAxu7QN`bqWbtJ(D87yrcd5AeK8wj0gW>$D7?<K^@k5#{2Dz-*jJ_|n!?zQf3pNj+Tg4HiU5u`v7*FEP"
    ";%rJUE+F$_P-8w70|t^*+`(c-#XUUpeennt7EjQ>#qZ%^7o$S?yJA>&hf9D$UsR$<V<pp}G+KiH@vH<y-prCktaGeHkEeB(7_hWc"
    "$y!=nvV|poDA|RmK*<5#=Uj3aaO#rdR8n#l5v3CFW%ElgPKK8}VCjSsOP0M_V$WjJOQ6N!RN}$Qr<8!D|DYs@{wj%J@eL&qfXOLI"
    "XX)&c7wi;N0>ORV64W5NRFZ}BF3IMN5+yl2eMbp&#LP>8G1yX4EIePJr&g4dvP4x0!u{JzAc?lL1hP2_C2cJ6RS7!2?@BsQrKMzu"
    "_LoeMa>;MBqyz!ADW#(1Tq;FBl*-UpsVprig~WnxDTGE$N}++?Te_Z<N|Aa$TzUW(q!cQqr6Ay+F8!G#OHC0zFGV18vJ^7)$4Y})"
    "*}XIw#YRgJeVtYclhmcO2HDQi*F3ep6qv@;(zmQ|sq`JsRV<UC>t*urhsu<AjeHq^a#3aI$HdAoRxT_<9`kM)?BhpeV0^llU1Ej%"
    "W!I^#46y*!GE0_RTZR$dx(tv$?J{rS(R_H8Rap|<EK6t6w`Gvgd{tIJ`DKW2l{E;D(8!98WnFj$%fQ~QF9YKAw=$qw%KoA~W&hIp"
    "a=4Ti%au?}xm*+C#N~4-v3wzUmxG|9Rt^+`e>vn!C(F08!t?Syu+qwrsw+QE*5#0e8z=|w$FST23VG#EfGjD8;O(_?UpiL~S@o`R"
    "^oGaELB4Y+&qRk`jx^Bca`^w>mp3B5S>8@T<=rG*J_4Jj{4Hi6E4`-tH~gh?yo6fixIyXV|Bw-+{^{EaF-*YmE~x-BdTWI;mY}vw"
    "YXxAjQ!2F3u~+C|g9Wss0v_S%3aApTs{p&kx&rKO&x*AGS5<5xg^C^62<hRS6&SiFD$YR^r{Wsu+7&m2+v7oPt#|-Q!wS&5HdR<a"
    "i?jlHmCF?_bg}|>xw1l7Keob;3M#@_$+IE~(f5j2z9CtW$Rbe{P?z|*0!FAv#Y<K<smP~Q6(9}#RZ)tgR+4@N1WGDuNU5R)skMqW"
    "GOj=g0K<xIdQ}1OvpE$=)@`pqVt7`?d&;l)6Y}5{NEyjhP9>#EDY{vyz_M#9L44X;33-iwDk09QU8zlRl~5=+REZIAf29HDU}W8?"
    "{F;8LJWiRF;0z>G-bP8fN<`&TDun}Cr8B~Il^C^tt%NpnOeIFGW0fd_>`<8s4amwovZ*Ym)=G?3U6s&3{Zffgqh%$4xmuNPXi?=P"
    "8CCv<hB9Q8$X3fkxL;0N0P`h6AP2EY0UX;k0wvlbK&L1tn9dS1g83{bBEVR^PM}Akf|c}*U^6udwo<JC_PxGf56K81T5T*i#%G=i"
    "P9oVMI78<IC<S&>aG5R%uE5b1Tx0n&0%)xi2@rVxEP(pQ3IU4VNeUjLf~^3dy^8`<>JZrQf-r$S1qqzE?u5XFWlRMq{kuy5nH&#+"
    "7sUv?>9oKHD!~FFH&lRh-El!MFIpgY%94o!Fu4U0q$G%<ivr;l5#X*~6X5avUXTJgF+n;jz7Rl4^LGIr<UT<$8418hIxheZeTe|2"
    "djyTNNYF~j0_g0t2|8J6MDPlS>!qIreK_O@reC9tV;YI(M*`rR1YhXKDnz*ot7I`DPuHuEgsnm%G^A=8RaOB;TLmW8<0=4|tJYIg"
    "6;LTvdq}qm8PUwD8&q6%2V+7NdWM@-aKElr0jFH`7)P<hH^zi27pRALqux@LKPvWBLG-=~d5QB?KngCYf@FGC0xhaarsOIJ6jW5D"
    "vubPAOH!(WpLDn?n=V!rVx|PG4AXVAziN_hRsBiY)#9|e8iwM|>XnpUy@t%IHv!OEy$|nx^<grqMnt|ErfOmJMNC|#>(xM#R6~h8"
    "yZR<oR^Q^eebp9JP;Jdp{?+!p_GmRoD|@O@Hq5^|jQ*{D#&Qd)aoHQHA$GXA8op9!HIl|f)yVZ6tL_l)-pQIW)gvJCRKKOn>feOh"
    "{?5uXsv!d=RRaJ;W(_XtnHoSe#cQM}xJHgv*9f1;8dXd{npeI?8|wTub5Xdb2G8fInkAH2gBW6N4JfuEHNesP*BoT!l{KeX#iR!C"
    ">e`wsEInKUKgFj8g%i%#09GnhBTPWoShK{68mPqHtU(E}12tasp~i<-nb*Jv*i#e05`8tn^kYqkaMN&>Yp8+af2<~+=T_A~`*^Yj"
    "*pV6`cBBT%Zw56O&A!xBK$EJb5d^LpKm;3Wz|*m;>8A0TS1jFI15JVTHT^7AQ}dd3)r`};8q|aHuK|X{vj#M>DK!Al?Wy_12YqY)"
    "<c0TY{^GewHK0&ms`-~%YQC`ikF{VX<=3JwT~rJBs(&p+i`8r8S!1krCcUYhMayb+XkYCj3athCZ+0!}U1rv9!5p#zTWg`&Gr#r#"
    "U8(&V_}$uLEZ15K?|e@!;!)>oFF|Ce7H_Ca?H%Z**8&fGv(|z>)LIEwLIrbAtsSI}YaQvwT300RYQ0gPs5XGN1k?uMPSs)z9j(QM"
    "+FKhg{D`2{wUI0?R*RQ0sumB#x!QD={izmXNoH*x&%9b&#4@L9LANNaMK&#@RzP{R)ezCFt*7MLX28{J+gajFZ3pYEt?d$_or$&G"
    "y!@})9&TP(3mBV2Ew1IXT11E%Y6p0)N9`CZT&xAt-KBPd_g2?_!r}fVgW7-TMjZsBp434&?{=Luh1SWj-qt!5+Fv)5l<OAIlDehT"
    "Qnw7>>oC6+(|gIe?koDC4)Iw3x<goT8XKRXyt?nmpzb1$cU5>iTq%pXJ2>8bB)aMlB>J|_iA9&!dC``-AX2Ier=RKoF3hOQqO!VD"
    ";p#FBqjil~)rM6tYZB^uu<dKot$Ra<>n2IE?mebIkYv3G1=ho%bgoy&m|qX|_$l=ZNw<C(ZL9}d%c*_?-K+<oTu{H8RO|QBwtD39"
    "zo|b?!S!coT|Ej2OsT&~-Szh=qy7=?sz<Ckzut+;>fPu>J;F+d>roA)y&jSx$LkT6^Q=$6!Bgn3`j_Zv>a#FWh#!Dd;8;C+#`;DU"
    "yIJ3j++%$|U8_f=NxL4l$T#(X8PBf=ry!vo5s%CDf8jj-rXTA613$0<y1<_rq-kRV6q8#T6j&>-L6tS9HB9GyCmUAq>cECgtU9{^"
    "6|L+W4nx|z;WBTRZny%=z2O((hc$nj)PR~edmBQ4Gi-=qiP(l@7VBt$5bd#se2l#f0@y7Ljja5(p$Am+h9TCO*6^0J8z5_Ou>m&7"
    "{f5shG1(}|Qf7^^G}@>N3$qa}m|~+Al{O;VD$%%t4<2tsDX@EuoA|dmjk{<^;{gsi-*^!Kkj5WaYDwcm-tkkTG0)0v#KS+O5g@w2"
    "Mh~8y-xvf@@<v3&O&g!{PlCo|_y~=qJacDb9ZL;0w(%<M#x7pt(b!E!jd(~eHbSWAP$Pz7{l+&W)A&|+YLIXiX@uL=+V}@<S>r!2"
    "gc?zpsR^EA6C&rTO%k-LNr7jMH>vP;)h2bG`LJmgIW}oSNUI51{@^A<IJHe1c=5C*l)IE`LeTkX6Qs#MH6h@<wh72m{U&fs)-(Y%"
    "x}fPMz#vU`c-iBodteVVp?G0_lZo(Wfcjt2WJOU;HgIyAK*+k=<U}q_@Fll2xq$ZC<Vw9wU{V=3c>wU#<W2LMK(f?mf~K}>6GZql"
    "n-W;Yt_jS5RZY1lZ`y=M$GNGQ<&B!!Id5}QH}CIlLbA}XX_&PGn^65yyXn1flRsF#ws{IvZ<>MPdEN|lH2-Eb^xVzRuj^^n7tSKV"
    "`M7xv>%}*3;hk5SfjT|X458~O%|}qmx%m{-Z<>)QxY2x#r|LBSK=I9w5OZrr3F?E*=(CcWomkAj8Gqt!vpX3zqlDP`W;py4&ESlm"
    "XpTm_u^A=Xo;0Vh%7NxoUXawBf$P-_<l~p-eDvha<$U6Q%~hOsx)}thoaSa!iEbXig=_}>aC!4PUXa!NiBIor{)?qHHvh{je`$dz"
    "-<B2;N^hCU^V(X3-e-$Ewrx@61&%E<poP$)&1)lDbXfiSmbomg&;pGB{g#Dvq6H=299tH%JPIDNoKlM(O4zq7XWhLmD_Lz{iy^hP"
    "tmUb3Es!6yYuS!4Y|Ad5bF^g-tM|4XggkHyLe_dMM*#<IIYsMQ&fzMxTwtj!Ehsg7x#coU=@yKGZ(FY6KsQ-TwB-&a?xQ^r&OF8o"
    "(E?J!=@z6MzO*>w&$pnjnA3uxaIgh6pI@{@K~tawEMKvfWM;RP44!tO1uUs!EyXM!*#en>p%$U)eoG5$yl&}WwXT*PGH>Z;C4-hx"
    "R<mt+!<(#I-trvx7U&v#wEWHzMlJBuZ?&RA)cn?|tT?L`bk$p}a^%`7&vK5f$`~hFHRxI^YA|WHYP0CSt#epkvvn>fUTvK(LiXmZ"
    "$m5H)>hi^Ft;<=`rPY8X@>>mg!-CfJRM@(i3|hC-53L9w>9*pP=xIf2zql2Tj(qD$aA{f*st9epLdvax?}WEPa`Ig(l>b_hUK(qK"
    "3D)YwQgd3pfzD_R5T0U)@D!tjJ3d3Uy%qGqj8<5e=USn@SJ#Rl#iLfhVO?7*c#BhOJ<DshHnH@MR+L8F(K^K9IjwJS-C94e>e*K0"
    "$(FVLLtbr?h$yznqb6RP4l<Z+kp4Z~2FZq`ww1V^Z77a)xNSYk(X|11^ssF!nYY2dQE2;`m;cswgqPiEJ3;MjXINol8+0YA+u+eX"
    "ZhOE>PPdt{+M+f~maA%m7o^k%d)mLvjkdJ`RdJv#fTcs)kg&9Ei(!TBZP2pyX-lM;ZAoO<hCh_nhNS<IwhYvBY=gAs{<bWNY=iu#"
    "cN+$>Yi%Gw47OGCOu4oumMUv&XX(#vojiSB+bEkZX?x9^9=45(@HB(ANtT{y`yYQhr44j%#kN0L>T28Htl-iPezJeN1jV%@IJUK2"
    "k)=}GHCS?HJ91GD?X#i5-wq{5rS>(fQr8Ya2;269!dZYBeA>UE!|jN&q_v-B8L{@Wd~9ty?&8z-3#_xI9pK=~_6M9kxBU?-mbX7<"
    "S&4RIKDVOXiVgO(+p<YayPXJ~^lY~mk=Q=J9WWDWcVhj=?XIYv+wRT^%i2A7X>U6U6@P4pkfmIEFom{1Wu=z(2o}?9M~7eD9*tT^"
    "?TJ*_o<aug8T3PY4jKXny6woht!!_imi88wI^2$+g?f7rrM36r7y|&0wU5x}_Sd|uyZtv5Wp0Or=kxY|X<rACatHkQ#T`JkpX<Pw"
    "FV>++aUB5M?(bNL30-WXPX-;!>1+oIRCTPO%^gTGns=bTckcL#WzKd$Qs#LF)WlAAoWO>s$)W@9qhZHY?2Q=x{EnNX)bRsd?0}<j"
    "rsHR7?LeL>t^*Q#J3Fj|i_qz-cR-{fy#r8||2kmPmvq4Q(C7#fo)UC;GCIO=U@%M+I^u*MsL4LBBN>NJCEpGx^K@k5=y@!5y#obq"
    "tvZTXL!+ad6|Fi1!XK&;E~{hpuRBnaYi9?XXr+!;Ui6>?@|5izcq^uMpgv*8U!>FtutTQ=xpk_cfsAF`IhVRS7t^**eX{Ocjty30"
    "gN>x#xfApIXiMi|y3u)>Bs<TOLFYA+@4QXYo%czk6WURo0Idyny3>wMKhy*21Wc{I69&(ePH6XaX3)mY5>%4ytfHHpH8kE?M~gb!"
    "NVKy92kOG~dkXISlh$=2n>_^<sCAbp?dXyr=`MLv?@}j=E(8muy8w0RnoUYwI%L>2AKy!9bJud3*R_gTyI_46bZsO-*LF(mLJ67N"
    "E)-mn={kkE)70JtCg7JYxX2s2;F{=k-6QR;hoszPM(4UvQeaw_3;ojNMMhl#q|g<D?{M1J6+`Y_$Om>k$Irm?_^m6OlDl9J*>^!U"
    "<arlH-qT&xbhN7$=LdYKVOIwZ(n)b$-E^_*6%N#kbL^wEE(CthbdBL8QKBra>m5!Kp@FXV^i7vgDYpxe#Kql2k=@V*kL*UV5SMPe"
    "tFyY5NV$6&m2`ur9oY?6qkBHQlkUYN-HocY9o--*Jn05W&ZB!BdiU-v!u`OI%j*W@G_xBqgT38*;T3crLUO1Zi3pqSW32PI8z8mS"
    "-5@3Ub>F}tf5dOxqwC%G$)_6*aW`T)uH6`w#JZg+uG<3#0+U3g8(OU0A!N|~l+JcT0<$}sHg}^-zTS<5l3{lSOSyN0o$<UINaEAo"
    "McA;EEV`?4O}ZO!7>rc&yIV=AyPYm}Lt5Z?cNd9v_fTthA1+8YDt~Hpj|nfrTWaZssk@>3Jx~3%8!xR=_n$ngryGcp_8z49w)adW"
    "gC5vxTY6-LABYXk>QSb+9#tCaL2106>2$FN3N5dD071{{nZt7Dd**{q*|U&EzwXh+DBZIZW!!u8QL>^36xwq=D|vxV&naLgd#*sh"
    "rw7t-*Lq;6ZRmmjuh0Wky=y%=JXNcw6bG*&^`2((?}7Moc@J*oik?XjIeXCGO85LrlCMP2kQ@5(l@bi+SJNr}l_q9%N#xZ^n)_-U"
    "1;0Wka_E&2IlMYf>aWgG$t%44k6uBxq3%^QoqqL<*1md9Ua#Pd?RnKp*Io^g_N!46ef2l>_D&^{UP;pKl_Seub<EEquim+sUx;}G"
    ">12CPlYXx;nh7>^p|iannD!%y-T*S}MSNSo7cu_eUQ`Bk?1lVZVXuG!dl9}m(F;RsUvDcN?0rS%y%1Y^+dE2ey%Th-_Z?aHLT^aF"
    "_X9#oz5lUFZl5^PN`3M?OQsLJ>$W}};p_rlUfH)76=nNCQWEJqMd^L045!_P8Xgz>Q1DZt&yp1S?5U&=<xgb#AhLL(FM_1|5cX8>"
    "gH5=yFO!D*a>=u=h%Ea?SX8$Uy!HouztNX|)TG(dkDG1Yj|iqjKcuL3_s^k){phh5_X9z3tA7!Y{QZbyuI$Ghz0r?I?4|yV^r3$n"
    "HTLfz%YF=M(ftSLWWN!h9sNhisQ<Wd-_vB+|1D-N2xp)IQ`L|BPH8_B0-gHr0u|c-fED%oO|X?IWQzJNX`tUqxY(BW{@QPc_-;Qs"
    "j?{isZyW9hW~a43gp&IaB`oe2iX!zRQuLue8!}k^P?cKIk1Jl=UrPJ?Q8sK^Kj;;Y`=Kr3)!$0;{hc^B)SB_>hu<>VkL=dJ{it(x"
    "xBnv;0{wqNQm7wL#cczSp;#~=31etLnl;x9AcAN;0Dhm^015=38BjwKd;lEmp9j!Y9v;wyF*<;Jgx<h>G9A#RX9Gwp?HGXean!&X"
    "avwn1!;1sR*B1{6Yp)M%VvT`;Js?yMVBnV;KpElIfs?F#aR4+Er-7@iyJO&ckn{#_Axk@Omvzzx9<b_x0Z5cY4_FDOta;7$0Vh}!"
    "1FkH4Z@?QV>VW{BE*OXs9x9rZ0taH**?b@o>7;=?R^BlHjd+cL21*_PT3vYn^fTRoQHmS@BDrPYBdgjEe5T|<gcFo;RkQ~sX!RiC"
    "FPVe*#~%ifZJ9p^WZod2f@y;&9CdwApArVq8NMBaJdE2QqPq%%&=v6+JPtn6AP|{L2QLVZbCtdf{s_eT-~*aD_>hbSAMvc|gW$)`"
    "9R$QpVh|9s-GeADzjzR#-^GK0WIKqV?Cv1o<X;V9Y(6v?Pep@>VAl<%(&oWjmYg+MLc0bLaBv<JP~0H?&EOzXmOl;xMgDSdjKvfO"
    "Cs-_C5a<f0L7=Qx3;_|RJ%n`n+M(&Rc}R<v4uK~#q=zksmQ&Qw3YtE&ip3>|_Mwc`&{xzp1c|QkAw+y7hEDS?&7pI|LkJ^n83N(?"
    "yP+#&JA|zI&qFs^^wZFf^m6DvWexp|fXa|5@7p<q&RlQEiA;w)$b1MEY3UG1Cntvh?u;4&eD=Ul0&l!Flmg++p>*t=g`IPRI~U`|"
    "4VB=Y4M9%ix1mN}uQY@}eC!aIGg3n%JoD8MYP)V6`pBDdhM?BjIrO)1#ec#TUqEmk7Qv%4EGhiJkalty86%@%RTjT84F2Qm;h7{l"
    "Je%b!hZn%L8D7jXdBb=@j}5N`@Ov0UU76vHd}Q_T7S=Z(-oX+}hWD_T@9=(BzdC%FI){PX6CFlcI%XJAwOzyKaVEo;gtMq*YdCzH"
    "l{|)jVriY>2f||-^K>4z6du!tT83?fi|jFY4m-1S+^`$%ANFL)!eKAgj34$Fo=qTxNrs=2=P-0+iiTs^{Mc|g%d`%o1pJj@RE=pK"
    "eocFaQB-f|@ZT(YXBedvnn$LP_6Vc`v`3^_=IV$XRgWmMlHG^~Nsr8A@vS4MM{PHPzN&C!85xd%X!~(wCpnB9qI)AJP`YE}EPWZd"
    "&5E@n_rZA^F~Qv)LDi$(Bd{44kH9{b9YO4G?g#<_StAj2d?b->j+6reG=jLV*vK$T){g)x6gq-p6Q(1dAUZKRm1Q$W#pu&0JpRT}"
    "DUi`eWk_jM9$Ivxc>MN{PGiM$qv|X!KdOOL@90ca!5E!So})`xlSh~FjLW0?q%*pbrR7G~L$PZVayExYk>pYz-NvE{qdRHMC<<zJ"
    "jP6HSx>3k=ON>IF{LCn9jj+-4ylBfPpqvt;S5QoN6upPb=uMt^ZS)qadyn2jT45Am`0b;=u(rsk2`ir;HD#%RQHZe~7`5b`UZW^E"
    "7(D6->9|o4h~JO;u;w450G?Ki;>le#3gzwHqtAs0&8Ozk0(g_7<-$3bz;j0Hg-3^$QO0O1Eg5YCz;$$#<u;GLhW9i&PA^B1J+d4H"
    "PRC^Qqj1wdgnNFb?PD+<EXOwR`JAx}yisQCF3;8;vp@)W3}NeeV_~R8G?vGU-N$Ot1CDj`?Bp?FGHUF9bbbs+TQdgDphvGoSjOk|"
    "R94M?t;D+0uhm%f+t+h=*ZbE?$@TRr61)}$ieK;G*%w~}3u^ir%%#`2$p7_2mN@a+omRj0$1Q#xK%KAgPwQTzRL+LiA6ez`8?fs`"
    "-vF5W_nVn4HuKGT-oNAxPz-i&z9PY!!#L=hV`TE?1WCL(iG#mErx5<;CsKIxh*rNbg9yVLKTL$6=+T=<knG<ip@i+57w8M$pk%Yw"
    "8)Wuf-h3p#an$*i8`l6_WPBza9-oarGCr678b|u<)VMxLj3X?%eH`VMSB!6^s_{dpGck_X&=2DvBR(3x3&oA`pBUL2V@e#i1W;rg"
    "{*LT8_zvT!?|Ee$a+HPRKq^*^qa?EWcp8hkk7uBs=6E)XnT!|lZ1r(4hw{g(St4p2Y1y^oT`WC!yqo3Tjw7V^W_*lg9L8URrau0j"
    "Po%$<#EQ4_eEaNMlr?((b}3Jndb^JoEPMNnaP}Nezwj32N7ubY)Zz2nyR3fmtvN5Sc#CIh+FMv(lW+Z4_3O7dq1SICX~|pU)t|pj"
    "Ce63Nus(P@Ae?*6l270M4)*ngIIj4FEXx#3K*GO$0>l`(2{l~m2~8GzFfp6OqbKIl!U;%pE}uYHsb~W1lGPJXKsYe5j;D7_V5qg7"
    "fWGtGiQS;fPawATeBuPl9Gp1C(kCX)k<r9?;jWi4fjsN>iQB?CbO(bIU`>ZkfHnPK0_BjaCLmO7IpGYI%n4WFFL+bcguiei67@AE"
    "qFDBiiRZjFVB!VK(L^>b&_u3qSq1ClO;khDWTKfBEhh$8OMT)E%cV~I%5wir{J}~)CO#7?U$R*Hq%<q+nv`XQDU)(6acfeE4oyyD"
    "`7e_IfUTR<BHhV_EG06j$BVv9uH@Mvlc-;KVsaf%i=W&EP36h`ykgPh0Y0lfd5HWc@ocV{{D!5RCy$}9%j5~+F-{_iJ9(N6CePqt"
    "7a##Qd6^9dC$HiJZc^0bT`YY-#gmU{a`G|Kc9SO96xq5-8+=1^>e?iblZKOkBNt2tVo;e3W;NHzFjfqogwHHKnZjZRCNo&>%Os?x"
    "MkXs*!(|eE!_`TssQf;O0&uRApnIK~gi5@`BogaxlW(AmG5J4MzB2idm8vH{L#gJSC@XDyC&p)`-@)g&@lKj0{ocvopzrVyl)ZzQ"
    "pZQJ&yS;<X+5LAgzT)3$Qs}$?S9GPZRTW{>`H=U@>uc!>DN9)b1q!s4rKP3>6xmGBgq<R?ltrKo7?z+yT98cxR3J)1CD>4-fr7X|"
    "2n7Tyi#AeQg<=peEJhLT%r|#tN-VaX`{!of<lTGc-8XaRTh4b5f=e?!6qWDtkQaL5p{hL2dyYD<^71I_wl_NX+5{R`?tw0KsaHrt"
    "8@%~6@u|0z`bWH#RP@LzgVXPAqxcoxhtxCV?V}k<9+qsP_Zh{p2O7&&UJb|tJ)~E+dOre~>|G7|?ttgddm!d|4=MVp=YxOCYr%gh"
    "V=3}j0)an3rislG({z;tXd_n+rtYuH9O}A2J`YL`IhGP{$!V1MP|l`EfrM==7m2V$+CNDGUDPHK@Jf_x(ET<vdSn?TSIJG3x?2Lt"
    "*Hs?CFyuiDLmmR`TtatexWsVx$iw2AJSvjp8F5YqqD}I$D3*29x0kFJhb6!#h4Ka(cPXx`{F_3nq@-@u(uxKNm`#R6WyVF>LJ4&$"
    "27^>R#Br4&!YZ3G-%}&R00o@nS85ieKT(BL^qQJOG3^wpLfh0l{B*T|Vrmq2p>zd`$0oI$x?EEr+EnoK1}WG`b!r_&TNN~Juc{3q"
    "NtKEswOKSN5Y@M+_fd4Mc0!p*?Zp~WknYP>6=H&dLWV*i<`RX-U9mbThAD7*RH*Z4e2;4fX>L_V@t>-nXwH6BFZQWMT>4jB8ouul"
    "^-pjeO_7(C6>B(z$;%x;MaB@(Vua=Qa0>3r;E2lR?wB<Uz4E=>6Bz^^Kyib3AauYO1i;fdpSt8S%Bga=fI7A^c;+&B3__m_S8NFb"
    "z3~B02L~(9qEI8F7;h0ThOP`Rqi$EYm{OK9auazBWWZ!DrSLX}_)nPM4NlvF5Fl@($SB4$7{Q3?kLNv<HkCohRLd3A{xVlm%vP?V"
    ")Qb#OAkCjs{7y#xF`18n5Qx7BZgc_?FpMN*E~8**IRkMto-a{cC10V0X^hqQnCmIhp088vIldug@a^EXf55EbdlWs!&=T6gk16pH"
    "OA3F?OfjYGQ+$Y<sml>Yp+GLTQ13(hl%oB)mBObP@=}TV8R|Pi3(C2qL(qZHSh>YI0_9na{MaU)Kna6&A|;*CN#YX?WxSahYgYFP"
    "8hx>5b$={Z9gsWgY*DRqg0qJPXXgcH1L2yX^C@kPhPLk$4F{@5kEEn7`X!3}PrpL3w>0XWn{^@R(lqFwO7u$VI7P3exZ`>~CA8`?"
    "im%nk{j}F0y_ltej7io<s6(;FTuRoENq(e}scF*4KbQC+P&fOXDD3-FgBBPXln*B1`Tlls-7gmxd~9GteaI;M<|8$f?L*;xu75-n"
    "`S3vN{VyqQzkiB`_x3>#TH)8xi)Z}bDca!Qp?2*5Nu4(Ocs-Dbq4-SGfimAT$a0q&fJ(DW0(G2dl4;~Y(=GVeLtHSuf(G3E7}Jk>"
    "-!UMyoM*DZC1`R$O=t2b8fyU7n{P%UjBZ|_NV*wA(E>9O)~uNX6uLo>;-;BSJx-aK2niUJ`I|yYU16{Z7?hzDo4G($nIchQ7UJod"
    "Mbx3%ECzhdKt-s+ETcZB4K~EESxp&3%v+SY%xs_$Qw=P}+hz;6Da{VNAPm5!38tL-jWt!lK=5pbn^V-ex2Y9{1~8O<2AJA>gBVVW"
    "xr?ZVL3S+Pv|(qr&x&#z!AiHlW2RVm)h8_UgQ{(3^am@^_MzlPn}O7Ug&n`nW<edo0;oCO0!<rh^C>>fVvAp6q5L$`;yu66LjLK1"
    "okZPFTBJlivJf}BYo}232Maxvj&`vqwD72NEg(9Lc9*EK2yI`p-(tyFFpv+k*r!u$lNfDp(y$X2!Lmww4=)ybpT;EH2SFcVWR({7"
    ">pqK=W~D=n;Hra!);x!DIX7C|aj4~*?G^-w)nc++4@wbNhKf(Ok@7-rCuQe2*tWABHqrtId$Z92`d;OZ28UymQRBW24oK9!;Xu*d"
    ")19T%_U=3-_Ho})_Yzl2p+gS7(KqgL(7Hkc*Sb0ylIH5E^cnXHrJr>-f<C0Q$2nM2yWL-y$qui;cN|kfX9v5g!95A?`>(j~@Ef+f"
    "R<Y5wQFLfC=(CEO!<6-Na}OGo@jv=<*BJ"
)

PERM = (0, 9, 8, 7, 6, 5, 4, 3, 2, 1)
PI3 = ((0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 1, 2))
PTYPE = (0, 1, 1, 1, 2)


def u_verts(i, j):
    return [(2 * i, 2 * j), (2 * i + 1, 2 * j), (2 * i, 2 * j + 1)]


def d_verts(i, j):
    return [(2 * i + 1, 2 * j), (2 * i + 2, 2 * j), (2 * i + 2, 2 * j - 1)]


def hex_star(i, j):
    return [("u", i, j), ("d", i, j), ("u", i + 1, j),
            ("d", i, j + 1), ("u", i, j + 1), ("d", i - 1, j + 1)]


def verify_tiling_and_geometry():
    h00, h10, h01, h11 = hex_star(0, 0), hex_star(1, 0), hex_star(0, 1), hex_star(1, 1)
    tris = sorted(set(h00 + h10 + h01 + h11))
    ups = [(i, j) for k, i, j in tris if k == "u"]
    dns = [(i, j) for k, i, j in tris if k == "d"]
    assert len(ups) == 8 and len(dns) == 8
    assert (8 - 5 * 0) % 8 == 0 and (5 - 5 * 1) % 8 == 0 and (8 * 1 - 0 * 5) == 8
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
        assert cross > 0
    def refl(v):
        return (v[1], v[0])
    assert {frozenset(refl(v) for v in u_verts(i, j)) for i, j in ups} == {frozenset(u_verts(i, j)) for i, j in ups}
    assert {frozenset(refl(v) for v in d_verts(i, j)) for i, j in dns} == {frozenset(d_verts(i, j)) for i, j in dns}
    assert tuple(bverts.index(refl(v)) for v in bverts) == PERM
    return h00, h10, h01, h11, bverts


def delta_int(p):
    a, b = p.numerator, p.denominator
    return (3 * a * a * b - 2 * a ** 3, a * (b - a) ** 2, (b - a) ** 3), b ** 3


def y_int(s):
    a, b = s.numerator, s.denominator
    return (a ** 3, a * a * (b - a), (b - a) ** 3 + 3 * a * (b - a) ** 2), b ** 3


def w3_int_verified(t, r):
    dp, qd = delta_int(t)
    yp, qy = y_int(r)
    d3 = d2_3 = d1 = 0
    for i, pi in enumerate(PI3):
        wi = dp[PTYPE[i]]
        for j, pj in enumerate(PI3):
            wj = yp[PTYPE[j]]
            par = [0, 1, 2]
            def find(x):
                while par[x] != x:
                    x = par[x]
                return x
            for a in range(3):
                for b in range(a + 1, 3):
                    if pi[a] == pi[b] or pj[a] == pj[b]:
                        ra, rb = find(a), find(b)
                        if ra != rb:
                            par[rb] = ra
            nb = len({find(0), find(1), find(2)})
            if nb == 1:
                d3 += wi * wj
            elif nb == 2:
                d2_3 += wi * wj
            else:
                d1 += wi * wj
    assert d2_3 % 3 == 0
    d2 = d2_3 // 3
    Q = qd * qy
    assert d3 + 3 * d2 + d1 == Q
    # Cross-check against exact brute-force enumeration of all 2^6 = 64 edge states of W_3(t, r).
    at, bt = t.numerator, t.denominator
    ar, br = r.numerator, r.denominator
    edges = ((0, 1, at, bt), (1, 2, at, bt), (0, 2, at, bt),
             (0, 3, ar, br), (1, 3, ar, br), (2, 3, ar, br))
    bf3 = bf2_3 = bf1 = 0
    for bits in itertools.product((0, 1), repeat=6):
        w = 1
        par = [0, 1, 2, 3]
        def find(x):
            while par[x] != x:
                x = par[x]
            return x
        for bit, (u, v, num, den) in zip(bits, edges):
            w *= num if bit else (den - num)
            if bit:
                ru, rv = find(u), find(v)
                if ru != rv:
                    par[rv] = ru
        nb = len({find(0), find(1), find(2)})
        if nb == 1:
            bf3 += w
        elif nb == 2:
            bf2_3 += w
        else:
            bf1 += w
    assert (bf3, bf2_3 // 3, bf1) == (d3, d2, d1) and bf2_3 % 3 == 0
    return (d3, d2, d1), Q


def f_crit_w3(d_int, Q, s):
    d3, d2, d1 = d_int
    p123 = (s ** 3) * Fraction(d3, Q)
    p1_2_3 = (
        (1 - s) ** 3
        + 3 * s * (1 - s) ** 2
        + 3 * (s ** 2) * (1 - s) * Fraction(d1 + 2 * d2, Q)
        + (s ** 3) * Fraction(d1, Q)
    )
    return p123 - p1_2_3


def verify_critical_bracket(t, r, s, sign):
    assert 0 < t < 1 and 0 < r < 1 and 0 < s < 1
    d_int, Q = w3_int_verified(t, r)
    d3, d2, d1 = d_int
    # Bernstein coefficients of F(t, r, s) in s on [0, 1]:
    c0 = Fraction(-1)
    c1 = Fraction(-1)
    c2 = -Fraction(d1 + 2 * d2, Q)
    c3 = Fraction(d3 - d1, Q)
    assert c0 <= c1 < c2 < c3
    assert f_crit_w3(d_int, Q, Fraction(0)) < 0 < f_crit_w3(d_int, Q, Fraction(1))
    val = f_crit_w3(d_int, Q, s)
    assert val < 0 if sign < 0 else val > 0
    return d_int, Q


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
        assert outflow[i] * Q >= FLOW_SCALE * (v_lo_int[i] * Q_hi - v_hi_int[i] * Q_lo), f"Failed at orbit {i}"
    return nnz


def main():
    h00, h10, h01, h11, bverts = verify_tiling_and_geometry()
    wp_mlo, q_wp_mlo = verify_critical_bracket(T_LO, R_LO, S_LO, -1)
    wp_mhi, q_wp_mhi = verify_critical_bracket(T_HI, R_HI, S_HI, +1)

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
            assert full[canon([p[PERM[x]] for x in range(10)])] == w
            out[orb_of[nc_idx[p]]] += w
        assert sum(out) == Q_expected
        return out

    # Lower bound: P_kag(P_LO) <= P_MW(T_LO, R_LO, S_LO) <= P_MW(T_LO, R_LO, s_c(T_LO, R_LO))
    dp_lo, q_dp_lo = delta_int(P_LO)
    up_mlo, q_up_mlo = y_int(S_LO)
    Q_k_lo = q_dp_lo ** 16
    Q_m_lo = (q_up_mlo ** 8) * (q_wp_mlo ** 8)
    pk_lo = eval_orb(dp_lo, dp_lo, Q_k_lo)
    pm_lo = eval_orb(up_mlo, wp_mlo, Q_m_lo)
    nnz_lo = verify_ineq_flow(FLOW_LO_B85, q_edges, n_orb, hat0, pk_lo, Q_k_lo, pm_lo, Q_m_lo)

    # Upper bound: P_MW(T_HI, R_HI, s_c(T_HI, R_HI)) <= P_MW(T_HI, R_HI, S_HI) <= P_kag(P_HI)
    dp_hi, q_dp_hi = delta_int(P_HI)
    up_mhi, q_up_mhi = y_int(S_HI)
    Q_k_hi = q_dp_hi ** 16
    Q_m_hi = (q_up_mhi ** 8) * (q_wp_mhi ** 8)
    pm_hi = eval_orb(up_mhi, wp_mhi, Q_m_hi)
    pk_hi = eval_orb(dp_hi, dp_hi, Q_k_hi)
    nnz_hi = verify_ineq_flow(FLOW_HI_B85, q_edges, n_orb, hat0, pm_hi, Q_m_hi, pk_hi, Q_k_hi)

    assert P_LO > Fraction("2613/5000")
    assert P_HI < Fraction("329/625")
    assert P_LO < P_HI

    print("Verified det=8 edge-disjoint 4-hexagon rhombus tiling (8 up + 8 down, 10 boundary, 19 interior).")
    print(f"Verified lower bound: P_kag({P_LO}) <= P_MW({T_LO}, {R_LO}, {S_LO}) (nnz={nnz_lo} NC_10/G2 flow edges, F<0).")
    print(f"Verified upper bound: P_MW({T_HI}, {R_HI}, {S_HI}) <= P_kag({P_HI}) (nnz={nnz_hi} NC_10/G2 flow edges, F>0).")
    print(json.dumps({"interval": [f"{P_LO.numerator}/{P_LO.denominator}", f"{P_HI.numerator}/{P_HI.denominator}"]}))


if __name__ == "__main__":
    main()

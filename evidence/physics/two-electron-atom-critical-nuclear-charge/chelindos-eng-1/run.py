#!/usr/bin/env python3
"""
Zero-float-trust pure-Python 3.12 stdlib certified interval verifier for the
critical nuclear charge Z_c of the two-electron helium-like atom:

    H_Z = -1/2 (Delta_1 + Delta_2) - Z/r_1 - Z/r_2 + 1/r_{12}  on L^2(R^6),
    Z_c = inf { Z > 0 : inf sigma(H_Z) < -Z^2 / 2 }.

Method (Weighted-Temple / Lehmann-Maehly theorem on H_V = L^2(R^6, r_{12}^{-1} dx)):
  Under unitary dilation r_i -> r_i / Z with lambda = 1/Z:
    U_Z^{-1} (H_Z + Z^2/2) U_Z = Z^2 (A + lambda V),
    A = -1/2 (Delta_1 + Delta_2) - 1/r_1 - 1/r_2 + 1/2,  V = 1/r_{12} > 0.
  The Friedrichs extension B of B_0 f = r_{12}(A + V) f on H_V is semibounded
  below by -1 (Lieb 1984: A + 2V >= 0) and has at most one negative eigenvalue
  mu_0(B) = 1 - lambda_c < 0, with mu_1(B) >= 0 (Hill 1977: H^- has no excited
  bound states below -1/2). For any symmetric trial function psi in Dom(B) with
  M_1 = -<psi | A + V | psi> > 0, V_norm = <psi | V | psi> > 0, and weighted
  residual R_num = <(A + V) psi | r_{12} | (A + V) psi> >= 0:

    lambda_RR = 1 + M_1 / V_norm <= lambda_c <= 1 + R_num / M_1 = lambda_LM,
    1 / lambda_LM <= Z_c <= 1 / lambda_RR.

Extended from the zero-float perimetric Laguerre / weighted-Temple verifier
in PR #295126 (raidwaleed-1) with additional nuclear-cusp and Fock-core sectors
and re-optimized Lehmann-Maehly trial-vector coefficients (68-digit double-quad).

Zero floating-point arithmetic is used anywhere in the certification path: all
operator actions use exact Fraction arithmetic in the block Laguerre basis, all
polynomial integrals use outward-rounded 240-bit fixed-point Laguerre rescaling
with rigorous scalar-radius propagation, all 1/(u_1 + u_3) integrals use exact
signed 2D Kronecker integer multiplication with outward-rounded 272-bit
dimensionless K_tilde tables (computed internally at 304 bits), and the final
two-sided Z_c bounds are checked in exact fractions.Fraction arithmetic.
"""
import base64
import json
import lzma
import math
from fractions import Fraction

# Exact rational sector table: (an, bn, cn, omega, sym_ab) with a=an/20000, b=bn/20000, c=cn/20000
SECTORS = [
    (3, 10000, 10003, 7, 0),
    (12, 10000, 10012, 9, 0),
    (75, 10020, 10055, 12, 0),
    (370, 10150, 10220, 14, 0),
    (1350, 10600, 10750, 15, 0),
    (4000, 11800, 12200, 16, 0),
    (9700, 14200, 15500, 16, 0),
    (27500, 27500, 38000, 16, 1),
    (15500, 34500, 37000, 13, 0),
    (68000, 68000, 96000, 15, 1),
    (43000, 103000, 110000, 12, 0),
    (195000, 195000, 280000, 14, 1),
    (135000, 335000, 360000, 11, 0),
    (610000, 610000, 900000, 12, 1),
    (550000, 1400000, 1550000, 10, 0),
    (2400000, 2400000, 3600000, 10, 1),
    (7300000, 7300000, 11000000, 8, 1),
    (2000000, 40000, 2000000, 6, 0),
    (6000000, 20000, 6000000, 5, 0),
    (20000000, 20000000, 30000000, 6, 1),
    (50000000, 50000000, 75000000, 5, 1),
]
N_COEFFS = 7967
NBYTES = 16
SHIFT_C = 85
COEFFS_B85 = (
    "{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;k0G%{#^in-~UokhyKV!+P)JOEki5Z3K2}#X20qUUq}Jcb%QDkgje0f6Bv-)PMZl2db}4k"
    "m=ry(kS=B-cxIf2#BH7iFG0R8N0x~K@A5W3axLW(W$2KhdQKvr&YqR@ydB)e$+6=~P|39Hukb$#pV76!D*R{uOnUAs=c?%pcknmF"
    "8P!b=T(OKdynhe+>@8#Vz6E%Mr35I1a$`9WVqKTol8*b;YlGSoMtlV@E$HZ%lxK0+_Ivti^f(}3th(!3zc`(A#q=NXJEvB;jULJC"
    "(h{{Xsk?tTD0|ZX(t{>gVq%k+VCy5%bI-i~P2GPlUmnT}2n>BS`EKLdIK*KQ57U{-KR)=&i#Qh_6fhp=6+tj6k$@zM`|AQIw7lU5"
    "o}`wG8{x$G8gxGfHMcKHkMQiAtg+UIQTI(5+Tb_#4Y;PY2X?hkVY4EBfwg^JJ3O$|NjDL);|Mti`-0{Nuv|(5sL|8d4tp}TmtN$0"
    "<~&r3tDmupfI(9J%{!#{^t$PNE);kdjaLi!MZ7W-04LvH<`UT<6-J)eKCaW#Xo6tK8SWye9Yz3G#zsH;+IvM86=U#)(_V_>S#+|d"
    "neRE&)~H*4(;azAG(&`j#x7r%RB;4;`zE*}gy}u*p^g@fu=F^g^k2XA;e3dLZe`og0vdCnUDwXZ&=de@OrlDE#YXS(P*prlfRcp("
    "VbvSFC++BHAYvZejv=X8L%4N>&t*`myr&HhCDH3)ixIBpLISp??E#$aF{<IND>^agzFO9O-pioTqDcJe8LFdOB^Xqm@AjK$)1}iX"
    "=Q1Y#>C!FG-x37f5ANlMmrs=-QIG%uEa)ymid)^x-+5k6-yvBj7@b1sqvGi_)3>*$uD3fz{UI0?nXKa<#EQF>%O}~1IO8iO!#J@T"
    "Xz<RNRF3W6a}0FD-evt`^jj6-Mh{xH9ZQC3FP+`qRb-2IZsB<wh6`EkG|xFa<Ca~U%XQ|gH?N`bEP@0{Sew9+-{7bdT>HBu2I>OB"
    "Ltx62HrDq5f>1be44bxsp$L*|=3j0*eI_AfIW5Y+&enQ)8!aN3?>ao`Yq&u7T5ag{Gqep(ihoVKhV5!mnkZ*tUMA{KaC^Ag-+xVw"
    "-&!)Ob<}He-OlMn<R39P{*~W%7cWk1bQ=R}B4;r$HA3u{VjyDRZu84HENn%2!UVmkL_7UiJA<_^J-5`9-^31{Ow;vqiJo{c%?>x-"
    "9+mDubd<F4VfF*boYn5wf%rr+;S5cfclZ1dyhL-}aid4&<Nes^^|Wr|V4-VWaFu)D(%2%E>l>L^yX3y{aEJ~7B&e6ZKWb_e|7043"
    "jKbxh*oS*;)IYNXkfzpED!sExgcD6bn@>N8<;A311$S<F8H_@3IBg)<x8)pH+=U$svy;YK^4XdI>xB6R8Mf8NlcrpfA0nomPF4@>"
    "mof(`Vn&ls(&`WGJ8Z`h7DHPdIM)TvM&gtXJ#EOW-WJwaRWtI)Q$8C`iT*AwjCUQrq+14mR@6T}3E<B53}Q&Z)-uaFsBf0*GS?_w"
    "_7#nzUG?ol%r@Tx&S@P5Ng8w6xO=u^0zID$fje~}A?Z=UhXtAkQq8DykdixQBwy6Fb~uy5jvE4I_L+ml08)K6$fH~^ExLZ*2!9<U"
    "g<axt;zx#A=<y{gg&nRH%l#ik69g6vV1KRPMY<|$JTuBl{58O!@c)7XAnHR_e|oHf^4Ye92<gOLIHtqEOm>vBfou1hL@Jidunkd!"
    "Qf{)&Q?wYp=)y-Q`@yhyld^Nb%#gs&zCq2n0dQL&C>GMvjm%{iC&j|6(W40vkVf!FjQojFGyl8mXy0(~)K26Go3!6JDQ~3!?FA>`"
    "UJM%0FfXmQ#_zl4Rj|bNt!o@aF-Crs0>A!m3ITrk3cC`%=sZB+A@u%W$CnoR<+w7g8`eDzFzX+K#iG859E_lt63#7@!L56$EBIMK"
    "86QIQpbfd>Xp4sup#{-i<ES^S9a;J=?Uc&~UmjHDyYuU&qS*yow8M*WgBi%{%?t?!L0i`<rk{txP=JysP-75PJ3l-}Tr+_?10v<l"
    "^~_e16;3fW_<J)7LD<3R7$sTiCihuyiG#Xo4-i^KCG9=^#Nb>${>^DA!tDJ-N;w+mFrG*Ff*XwV@%reRC&07er_(}a_K@&!+H}E6"
    "G4X~)J_59s@50Nkvz;I5%v`9%?iQY{AzgADr5j|_Rx@fh?+3cR65tlNeVJ9F6W@3|?U*5qyx@-0^vl+!OS0>L4^3_Y$Re1Rm~@9I"
    "?34DWTTW>$e4-O(47fKe+OX(rKHMir;p4C)v!-BvsaNWl^(f+C&g50a<oYCLRQ8K9=zhqsj07hDZUOnOh7pA{1Rggxv4IA7t7;i+"
    "vr_vK`T-E}y}IIr4$)1TEopqE4~->JQ?)(~EPlH`l-5#bo+zO$+Msr^bRi$1%i8A%=4430(_lp|QkLVyoDlmN__hS*W(Xm>rea|2"
    "xro)te^UBo+_N+Vh3K8uLCp~#q-&z5GEP@W5|To4w3Iw&*}|@?IxZvWRt@fD>NZgmoaq&)*6-9jmo*s`okxJ1lu&b6t1<}J`ZAkS"
    "K5W!^8^%L-Y~}-H6_COtk5;r~w$%%gni)S^s|HXp6CbjCut4;NEE>ltadHNKT50Q8)B*K`2Z0Xb<?eJy<70%Vb!I9zdRASTf+bL@"
    "=S=_<FPfx{-Nj6*kU2QjO-+Co*C&bMHFK4viWMqB%7K{uc5yTkph+e6mWhCPnI*VKdQDdihd4GJzuGq#j8B942a!g^(zdJw6OoiX"
    "K`jU<i@&`oy{<1~@~lDd#|L^2GrT^y{z-U+UGrt9`D?%!pIRE+7m#d(cR6(VrNd+uk6Rj4Z5m#dp0H%RRv^$!t&h<ffmd!M-Z74D"
    "wu*upj%?z4<qI&-*`zKD^7YS#7qhD*QhMy(7GZrZJIosSN2Mx)Se;J&I8B1cEG9ON%tERp&8bAe?ZHEF;94}&eA-3HJyNMySR;ML"
    "_P!4_<qv)tIz=3fj>0$>jHd!Ebzl^1GWKWVJSh4z&kL1hgaeMN)^wEoywKg>V=pG3RV&m_zue0-T3Uzof8wv-!}5Q+&w;n4L^JBi"
    "JfHb98jAm|*u|34aLO?4n&hA4q(Vs;Pw_(rK2E(3jE&T@Z?vA^<Rz0|8WU28z~Wn#k!avpqRrXJ^GFT*+fYiZW=8D$Q{6=2ZME<w"
    "Z7uGQD>uVC<+4A#w12Xaum^4oFX5mnt*-)v&z5>c<q(at$Rdy++3@(8hP1AYxr>(dX<Ms}1GMWY78iPWJ7qD!N)=V_aWnwynE<l^"
    "B=_tRnWBD?_PFV@R-ljBFhGQfuW#!SK;8!x_!wkW)5_o3M3Vyj=#RyH!nj;MM^1@r2o%$%+jtkbtd7BGr=8uFP5ROjSCas_1|0gu"
    "{asU??o15FIn5Pk^9I0z-ZL<76N9!m6YAO9GArsqsZ<lf6cPhK%)G%h`9F`CH;0QYQ!El?p9n3*j)QQaI4qL|S)2I5$q2x2G$c%l"
    "BVlCM;3<(A_ou?iow+0`1Y!_RwF(qnZjMjgqp~zCRhJNH6Iu#wYL-XRt)Apbr^l5cqRX<R67{<uf6V_MQTiz3{77HK?RrawwKG#f"
    "R&#sqvtmvfc-z~kPMQDy%f-o}B4zc%tIDSku9G)5%5<ir21c&4-3R|;linv{4ydtjul`vtxlfn<yNISuR^wGNsuak3?l%f)N^XN0"
    "{d=&Nw#_}Pa~WPj9iV_?9&;h)M5nqRx{Mg1v^mVPM~gRyw0nRAPV4trgzgGJW}GIGU^A5f-dwRq3w1QXE}Z(ybE~lS+h@|JGw!(K"
    "H!33T>}5e18D=Ez`M>bIYB;T-&LuVhuJ!THDk+8hB)nKTW!+N%*s{7RJ1(_dQ%gXZi{H?(P6&%M&P#B|XNxj7=2mwq?<C>byeBu~"
    "PopIMvlb7s91)Sy4>pv^J1`_#sd|JVIu(rhs&%2fPsd$8J9|eH3v}DIqcS>T4ZM6iea0sBFVymYKKe5EzgAke&gdmmVLeguIQEPp"
    "@i-RKhmpv@8TRHBbBxk{!oM;T)ych*CKoKy900hClT>dXagE*%6fK`>ToH{3+%jsdR`C7S@{uVoyr@`5K+ud*$8^BozA&Fp4n3#Y"
    "2HQP9hdFB`NFFN@l&?Nt`WaDM=*#pc<CCq1fG=@`vf@wc+odJYwO)X<mnH7gh+3>^fuSrA28(Ux|5=aR#5ft*3hUT8?a&5S>ZH1U"
    "tmD`;VJ$!{;r+`<In|LbEh~~V&}$<swO3CZ10F!jNy1`bzb1~9#)0*$z6OOft>~y_)&_=eFTFG$e9_RO@NRvC{;XwQBpeRFDfk>v"
    "P1|M))({r){6$BmNT~vf3GbJU^9Jw^-kQ~h7fc;|5a)1@gF<emza;UV9(g~>H<T&dtrxAe&*eeZ6TcRcpynDjCF^6?D}#%H{5bCV"
    "6!n%G6T42QH43YLE(H1_immqP?bS1XsNOC(7jAJIqAJsHGUsuI0u5UtP@B>5M;YQ1q@(tHa-Kop!&$HSoj^1YO#afK7tXms>Ugv$"
    "I7*_rN7Eu%gPJYgY7h__k}`(|Q`Do(43}Ccd)h?rq*`$-LPLC^z!4hs(78>5l|xF$x<?yOPW*eFg&+%)5&yIJ!rP>5kGwu;6N$_~"
    "bDmwq7%xVX>KS--?SukSL-87kcn2kn@}=XsL5;c{l(!ZgT;(`1m67=b#AGX7Of`!Er_Md&!Piu4%8!&9!w?sW{zs&b#zftV<<(9("
    "i0Rdx6@$^Ls0eOLm6S=rxD=o}C2&T>cgFFs>wZ@SpU5R{UL>0@Kps5yS!wdjz-S)>fAK+KSE(ZPZ`zeA`^5lUO<x>T_7o(weN1^j"
    "*gKK(1KE$OvbNQwc2r)bd4upsa6D4rK6+x_^OMh*WwFW`!uArzTXEQ&d>&!lri*Ej_z_4(gr?hK=y+W{RLVCwWT)L8-?c2c78Fb#"
    "77)RwmIpdVL^HZxwI(u#z)h`9N=&;HrzhAXn$adrU+16M&2(l8h~}ql%<%m*g)5==d3xAc1m}5<zY;U-R-RSKPX$@h!0UeygWI^O"
    "h%$3n)O{l*2q<TNj$cd*NdqQ~*t3B}P(f!T%qF3Eq6P+PV(+IBt$siZAMTh7FQzt&*m=N<$>L-CicqW1Qt25iM18K2^iR@JQ#{{F"
    "ev?tY_u7*nQP-LmqM9S*O|AeV5mONtKv-j=nuDr8{Z=?XscI?Q;7r@i=Ns&0p9q{O>0$0H!jLS;X;Tk7WkGbRo4kBTS?8eA3#Z6d"
    "La1R@lBsPLB8<*PM9f0+ge`t!?pd*@L!l7LOog`@-b?%DZSk6uon#{jCyAS!tP5e*gM_V5kdcb=r)|8pHgCFQWpv)J<Uzt@VbUyd"
    "%EnV9D_nRuF5J{v-}S@xGO3r!Y{E?>dI+Z8Rr}2DQ>8B(*QArF02Rw|3wl~864>kYG>*ja<r9|*2p0(0^V;7whyD10Vc)2c`0tgz"
    "5qJek`bzDw;IztFxvm=J{bjY2uE@N&uvg(?#kF&sb-cBn_wE?v(>W>%2WxhSAY7l~-oe?@=yG_)OosT#+N5s3N6?}L$!y*;&%75}"
    "qeqmP5u%M;UYmLe7HMj%GV(7FonR-7Qo^uW!>**kS{MYsJI&UrTRx%+!D!JVa=TN)8^oAAwNYA-kO#E<4M`SN9h2o$r1R#HUaiCB"
    "bQ(NstQ8ER&NkZ{TYgWo^871vOzv0fAV?WE4MZ^LfNmq{{F)?JmWHM2sDhn-1b42-I&`)ZX58hkloJY?2Ynl7COA0B2&cAFGeqo%"
    "W}N<m_-@e8{}P+IFiK>?A8^cAikR-_Z`R%mt&;H%o9RqTAHYDHN^{vc`G^K}bg0X?I<3IT7tlZRDZDG2dWC~7^IhCnSYxA0@PljE"
    "W{&>ayWz{8LY|p?Ry1Y`@1wViX2rm}h=y;2`;ruQ2F5WG8|E(7b&?!ZgJ$GMQMcfmPA`GwmmJJiInFuxQ0^O<v0C6!jn!oC)S82+"
    "&8Eq1ld-D?VNje@VR`E`0Zh%lvBevTd01d54{{z6P#(Jzt%JHz=;hv+h?=nE4za<46!M@-_nz<OnUeDeU}HOZ%6dDm>3`I~ES8S2"
    "u)>Dxz03}QRZhk&$?j1zQk%k7n>y(gdJ0=3#V6Q&q&GJVq+yAInAA<VMlvltgBD|bc&}`eT>jd&;AsNp{(T+$3ox0V3ICM=^OQ<4"
    "?2cb-7BW)@Ib5p<72X|`MeK18v9TU~ZlvIwtEa)BD`uP5<81X;AOovP@b<a-MuxABjQ~<6i6UCk+cx*LvW6R_<Z{lXAYuX1N8qsV"
    "mPHhfFTi8ZusU9SEco)(8$h&^xoowv<BNvcdu&&qKD3KT&vc@gMq>0mCUjT_9_0I2(Dcd0-X1%evrO7{#?HJ<V;uJ^{e0^RW4M7X"
    "E1e|YDCay(4*3iS^E<ELV+-~v1i88~1&@OKnNIu(i@%k)C^8gV<RTd<zGKZhB}}EF8S?u|ji+%h)5b6P&>-P68g}?55Ap=OGU8YI"
    "Jv=PF#cm4<FJFTmCB6#Fln63B%*_z(R~d(p?M))3OO6ZWOw4k3ln_;seCQBkYg+mO$l|8v8Qc(_-O5Tx-dCnFR2YN7K4tVDN+&R+"
    "v<a)&{cTUFyVF?Fk0*rZ@Bu&!+pm+lq>wWj`GRZ~COa<&Y;QW=){lYRZ3&G2AJMwkGe33-CHpK3NB{=;f)WXA^$!V;ok*l<GbP7+"
    "-^=r7ID}~(KLUpuHrdp?NT;R$SW*QA^<WIB&apfi{=#9K1o6+3D~Q+$hJ>6Nea7E8;t{*Lg<8@@3P@Ys+W#{@-~t6`(lKhWLy~dM"
    "W1?SyGvLU1YlkTyPE`eW;cV1Nl~6;d*_UB3RL=#Q0>|8IOC)9E87+~-vY@;bi41&f(^eJc<BL!WBhHRrum}@ZW@ZqmexQcBPmyYH"
    "5y#tzw4&2B2#&)`Zn_bXFd~;8|1$L&FSrTdTphJc=i1?Jyy{v{Dzr#sST)Z563E|!mSz(~3Cx4<Tu97NPImiN{ME1qt|`!olZn#N"
    "ZZV|UPgmgjmQ#<3^){GVmiVw)Ewj1v?~8zOvf5En+4|82DSSxRt)$VM4S~V$9}!@}LOcn>Co5Wb%PtZ_?<(Iwl0R+V-237S1=%Mn"
    "cajuu7@J{#?Z<gu|6PR=qXNx5r7;LtrWv|9`aY1@cA@-)7KaRc2-vGgnv*S*Yd~Ih1bU&G24z+D`Y54^+hzx`6KCM6Mj`q;=&|Vq"
    "#Se?YgE0Ja5)sfg;HqV}w*6cd9hz|<>o378$8^n$O*+K}oy)PakBA%z+k9*X04IPp8UC38^?NJXrKmyrZdI%Gxuz`-9fB<)VZ~0V"
    "8Zr@jZOCL`kM|lSC(EeUW_9NJ%8B9?C)ZW(yyHPb&t>US&hys2eH6gyZn$7Ce>v@%Eh497ezEqKs-oP==1sX=?0`x7Q8@TJrr_sZ"
    "qiAOt)!$lI^dg#rT}n@PXMH8EzA)sX)iqT0tP!Mmm57H0*@a-%On+1r946sQG15Kd1XDQ}Hv|EZSrwfP>73q#o`D~YvwxH@s=JMG"
    "(S0TcyUgK}zm;Tn1b%7je;gV)CG`s-xZ$|Pk}M@sXA2W67n_yVGmW=+KY74@sbuY;V>#V+=s2!dS4$m$kx@6byU&$$3}tE&vQkf!"
    "9k=ml;O<~68n_<AL?$}f68nRgFup~hoIVB%0%<219}&6b(>Vz8ib|1SncV0;mld0##lGH}_0knnq6LF^JE-7j``03Lr*WCWMoAV;"
    "k1#&r!om^G6(U<sEC;^0RbD7oT{_wO`GmvcaLI$+J|v<F?@=PS7PV4bPI5{L*?<oC<V>4;vfH@>S$$F7W@}|dh2DOayn|W0@Q)_0"
    "S~RnLIrB0AWC%`9ud3*G;q?g9-!rC(1(|ZgTWx##ho8*;Xr&Bj%yi<aR8Fy-oO%1{iJ8?+p~d(qZmSO&LREuxLOUIHlUJW@+@z(9"
    "qA8*a>}*)-b9JNdsKp*nl74wZc~8R>6%y<ch44!DytI`Zh|ikuOB8d>WDi!eElbG;-e9+Sww=7?pnrwZe(3a9cj${i*0LC{9bmyL"
    "8S$+EVh6k~NveEGnnmuyLI<EyJ__lNq#LsfnDa+72`kaGBS~EUs(Den7Q;SlI996+O4_{2v$85=I1I}lG+U0OkU}=Cm%HWIWx*?i"
    "O9Qj>yF!IqKdYCf3q>9eu4e*>jHEs5mpzEqI}bAjhZpcUx7cIZql~cpd2bh$KKcm3jh^A)ud@8r(>5&Ju(7-xiVzoU8RJm0ru};k"
    "Rs*%gIhBZY2NW}OTbC5LAUq1Wrz|A>eo_Dh|L_DOJ6%+M_!^KWdgP|jqfX4STr>TwaF%Q=B^N!=n1gRw0RIftR$8mLTqOQdRB*^>"
    "m!GQ1JYobdkR~>>q<3n>#r_>;O^|EY%xGe2h_s=Rmyn-45lzB<9DLp9HoZSdzOjQ-+tkRl2quv&o#dt)=w(}-yNm%7{O?ALnO>JN"
    "j6xtM)16S%B-y!3u7VFX%*s~<m#5%h?>XfV=BMT0JFHkGY58Nk{yM@xVP$&{1^$9&4#vhBDaPgQEb{a9G@|&ZOd5lX4xNuBI0V#L"
    "m)uP_xmZjX6szqIR-tWL7i$WX$zbFhEA{X$TZ19DolUv!@#-Rxy#do^UNs$46hu1224!NC35SP&5i(__TJ-lVCb6)>hXKIly_aSC"
    "fj{X6^O|;tN^WJid`nzd+i!6c38#qDJ$JuNd4U}?gYu2&><Dext(rd5a|FVE*hI-Ha9-9YhEg>pqDWw$W+VbhkEFYD=_<rf3U7oC"
    "-q27_vl++NJioRP@1c&!V7Y_P+y3yQcXDUC?fr^%=h}Y4z~paew`T^o=hx+nx~&C2hH7bLY2i3M*R$(gBTG2CC)Jf#9%DoES3j;3"
    "1FF3yh`YX5ZzB6}gJc~1-`eZ9-}l4{Dq!y$A#q8}gAuJGpxihZI&0>wbP@DrIrfe-f@TUH|7_`o)gF34iX}~!!R~18t#M8Cc=RJX"
    "m`M!raK)^dgg}jO(m@J(pT^d1K&#MV#+4mEldRZISCBZhnDTM(*$h-WXxUfZbXGD|9j}bM3deO2GfMuBoQDWx)w=Em(6trwR_;PT"
    ">(gaCMSk99@DvDaQuMMArP)~WCNSSUA!ujJMHH?U{O|{v7X6qJ6NO^J^xPO=^maJL1BWa@ttw|<5>2M!In6y9yas*~xf=LF<ihHn"
    "&4U8n@n&uD1kuzL2MGq3!n754QZjEF&-gJKX1_!!vf`07-8-IXj-#s$Q0RFq{In($D9j@I<^ZPTY<SezKIiP|t~m*a2L^D`D~!rA"
    "q0qaZX?L&a5I1Bkn7#8{N46he3V8Iven&HMu^fjlyobn`wvuHEO3tW4g#|YLs`m8et$Hn69N+ncaS*LSUwv^{@sTlv*va0^YHM<{"
    ">$j`ikl|Z`WRzSwO6OaSv&F7^JFu(bQMcqJ6-!o@wKyCQ%HTb#Sdwa?ov)ZNzf5f-t`WxixTtfIs-p)*VsL_x6T1~7rd+_gp}cJ4"
    "VMjmZeYHDDMZ6tRo_WrDEr&yL#%E4$WJ|MZIl|a3Ls?a&XQw#0V$X5t8!S0baRUs)d4^Q|cp%qdj<!XG)f0bJ6YF(8w#I@1{~KeX"
    "7e5Ttx7O%n@vzB>U$9H64bGz1sLrHlya6v-AX`;Pl?{FcynUKzd0GBn%5pJ?$GFc-V}3bCy2kw6q>F0=Ckxo#ls8-(#!y8r;dWuh"
    "oD#)MU>^RDJdP&B4dtUSuef=ahu@Iq`R%excD$#qaWFHn_u^Do5LcKm2<i?4%MXU^6Xu^TTcLl<x3%p=55G-*g(Q-7jh`Jj)5!(|"
    "JNmQ(`8VBNLwV@;YyUMO<P}iopOodUufuF2jxF0iC%cw3>ftvQRO;Nxcyz<xU(Aq16q2*0CBM|b2Gm=LrhOk)0{My+{1b-gpuia&"
    "+~~e}7ml0Uc|ILD<Wf6xB&yi9SpK<w!2wt#EU>>S*`MHVh$2mC4`E((tY4}$bO;976g>HD2T=5H1DY$nTqc7P=gskbDvva?pzxDQ"
    "mN@Gn^|Lxdc-0hyn;Ya({r(WIW#dL_PM|)PcsNBBjQv>Fl0TZiBQ;6sB#qvP$sN7bLS$&>AP?b+ZQf9bW~QU3*ajbU@BG{=Gl1WO"
    "<`Qj*j>KZtKf`z#bQv@NANXn9{H;>a-VIV=;&3#BAjm{a6iX?>ZI0BnS4!ZScw*3|5yq7k;dWOpmY@zX`tH-HQQx66Z`Bn(p2$69"
    "%S|c{5K61i4rtPMZ;(v*0qi)LyBe7>##^q4a-^NY5<`R>BUEaegnnQ*9xe(n8QsXNH0b@oP}(Z<h#=hz&9T)90F_`A${ovMW5h*M"
    "&Q+!ZWc^;&zrpLLn#Xml*d1?Ps>C(R^(CZw6_$fi+Mutjv~X1ewEJ{`O5_Ry8DLnj@wPRPJcMnIR@PP`KtQFkR1lz9Qv$If6csSM"
    "AkrAq59TQlh~B^duUyHJbP@Ux<yG3Q7yPX!e-*AG<~@ZE?%w0(GB!0Mf(H`+DV5T3Y0&!;d`S)k@$a~`;F#(LSg>JhCOqGG-0>@`"
    "L^?yO<Q$xA5?aU;!$2(Cdt?0(I-$mGHu0t8x^)v-S=QVWAEP$<$7enRC3^#PPn`GUg@SP2n`v0Gu=n717ak}dB~P^ZnZ$6*wI7UV"
    "rz2r!O;~=R>~ewGw9=dB^;Ih^^jj<MjyWzGZzE>@7+X1_?J^KGJq=k`7PxFp_Mtqgv;b7WCX%_mJiFTkEh>S+jV4|RmlGE)95qc0"
    "S7O%(f-z4uYwGu;U0lG#O3sYPXmoU!Ns@nW2vY$>m&yI|2(afmFiq4FH;<HBZt&PN->bMazAqBea@terIP#*_(mv`+hT7s}QaA(^"
    "5r1j|%ixu-IacsYon3*jd_jr+SjESL$ei>mfX0=q!%lyXtoLJT>71W>)^G#3%w%Z?dX%~v?o<7^GG&P=TzuX5fN6?FWmHy2VgxEq"
    "i9@-U_4?+CXx7^Fec%lE8W5{=OPEa;iMl%W__MA@FKV6UK<65uL}g=0@OY}r(+l;MBf;UHW4u&EAmKld{%tD>G|7X!6GkchEtJJJ"
    "=#O4+!>QP-G2A4;O*Vw)@a3&p^8RqTtHgq7j08>)*NQyd<M7#6&0_i6%suunD!cy#kfm%rC(N^QYJWr;es~Gro_@#J7!;aXd>TO+"
    "I6Et{vC=mkF^R?$Sc&ONbPg>=XA{YOZ4|wOA%O=*=7D)8FkG)I6EK)MfJOTxmj1<-(RJp(Q9~d>Um)}u47?mCl*XX>Se<mwoI$o?"
    "FV!$Eg1mxCOcpB2^5Y)KE#d*$J`xddS(k1)HLEvyi_2sYdH-EUWWK-$+=X0^+XeZ0iiCC$>l@@+-zivnZ)aR~HBd!EJGyYna71gY"
    "e&I$7CA=OvexDN|dJC*`S|+U@g+4gD%zFXGGf=kpm7m@Om8?~t0Up?g6Qf@w2D=D^-p>XU-lyK4@hUI^o3kyi!#o)$I%RG1W13+!"
    "F^!Xu61*rVm;hR=pz78`CbfK9BJS;Qy+1`=d^bbOznKTFK)Iewr!Zz0Ip4LSuEfLw%k4xfTxzFk`z7;Un*^3aAdYCaY`h+ERn-WO"
    "6f(!mg%Na%qh>)#IvfngXJ<oI@VBDsQ@!Cz$XCM{Ln==gtROGrahZO#71=@uj~*7AzavA$wQAT|#R%}y*s^VwCr2EEeA$4{oL4C6"
    "Ms6=PU?DM2l`*)Y#mKr%d+cI;`*YqQ+?$~pU7(Jjh1YJFy3KQ`1Ad8I(&$+uTttC=s?|LfSjoOt7;c6<7)rQ1rX^RotpFDA-wn{2"
    "4vg@6?QDi3APF`f!l%OMog|G3-Yb=l9vMU5t=(%i`IY#@7mS_vnu!NjbE}6L;cd{G8HuWjhXeybgG1f=fSI%F^s?ESRRkePy83J7"
    "j6sptki0t6kynz>WbxGcd;_2?dqQpE=@fkq>J_SX0^`b*fI%0FHPGy^6(@~GP9nq>UwP3hww4O)JCBsSba*H=NB)Ggou%DS#v(~W"
    "F*#5)L9ts#-oPv8_Ibl7-8Mz3q{@P^Q)z#3Ih!rjQPZOh9WbA=8FmI?0@VhrX#G8{Kn64Fu2d>MFSG@nMZ~i@Zz~J|Ay32dkW*%T"
    "lT598$}h%@I2j~SP{p=~V@J>H0438lbH?x0e3S7qoE0(HWe_=hdM!Xy*Qeot=P9POg;XZ6x$MU%1*7}=apOk8cC_)&?X~uD$7~)-"
    "H>6npQwgIXIPwm?;7pa?&pHh;B9eAyh}GAXDdh)fCQ?wmiYk8}za;K#FQe4A-I!x**eM0_jSG}z3c(BmbIZ*SiV9FQphMPug{8?)"
    "%^mX|gJaV7^~A(^=HxAP5t&V347Rb0pMNg_$2DMJWPlGDqQ--gO37!R6dc8B4ka-;Kc*9%XebkfOKU+#EX$`TfO_iqXU=sp&I>d4"
    "U2OVEN#Q}F%(?VxD~(kl`RM_Z6x79o>qpMoKe}hyKxhk)%ddH5SO;l-5a~!f#Xx7KoKVw<JJf$^o<TLA>n8A}(HHf{>lDU-KN|l?"
    "<?=j}p0t@<!<0CM<s!VKj6N{iqhkNP73*i6=x0*4it(mZE4D>H#~ojdI5`M8EV+P>OKb%X0UCbTxXR);gdWOD+^nYzwHP0WwV!ns"
    "D9D4yD9ADIV5sfpp~fwXr|WUtP_5|k+$mw<eZeK{joXq48$Vz!06%(&Yx%n~%9^h{TF*v=F=5N*%6^93aV3BW=x(^scrVw%)AnKT"
    "IB9`$1C*Zt@p*V#+j*MR=mOaB5PZ%FgTRw<00)g}sS>7x{XP=-u0Q~h*6=t)-%XHv7#)I$`f9=79;)?gvmwJXI=3%>%t}s}R(`g7"
    "F)cD%u96Tfw~2b{)Pt$YaT7eyX~lqtj+jVA<+1eZO3Pw@b-h4BRjh4Q$f^Hp=Y|@wVE?AsYJ;i{esG*Hg{Btnkd!wnf-Jw?^i#*N"
    "Q<P<$VXjiF^Pxe%Gi^$Uv{D?gQ$oqxY$X#o4)*v~Uw`RIw^SnY*~f4O?E9{%y)>z4#9}6(FL>q64Tg|$<bYj`9A2QOkN^r5?9tKj"
    "+)dddG%oSjkMBe~8+CyQnY9*Cy9Jzfr>$2c({6f=L>fe6+t#X8G*P&;uKx1g`g~dPJqF-&v_PE#Jk2}ThmkJBrAM3Xy>Bn-FIz23"
    "%ycM#t)d+QqI<EExS({9ih<h|1#2(kFX4=*1e`KtQST9L;$ffx6<|0rrq)UE56#3nzw=~~>d9Tv+o|&(t+h~>)=bfhM|_Kq3ontj"
    ")ip&@RK#o8E<4)+A#fs3d9WSWd4*))&AE=#_t<>M<mkEp#-NZAKgfS0Xjgc_!&BN&+8#5{yM|D6hi?C4v$muYUC(lq&DtL@$vv!b"
    "3-;K<e^!RKE9Vy?Hn!G5C&X$b=)$!DB(lOGm%X;huhU?7*V1J|{-*Z7qi0HBka1oizLPQy7&1}n_F!c0L;En}$6@#Qgu=+p<GcsO"
    "K$P{e8(FU{so<!q{|mt=`@^)fu+I$|j|af2wguXZf_~p{t5ROw{-7R{J*9+V#p3ElD^3<A4)<dYkdtX#^!dPqoXAS}%mGAo^_m(&"
    "Y7Yu=56I=gr_FA`rdaem3SbL0ergm~FT+nEMR7l)iPqozUjo=?$#Cj9)4``Aqtrog8Hg5a)POpnM5lMT+oHtY*66NRYRPim0L@kI"
    "(Ui^4NI2uc58ZfOqHJ0TPggey;&4;7)pDZx#@sO7$zcWvCrW6w-f28onuNL;%ClW=(bAgUU({QydM(LX`gFL31_|=|sgaS~E2q0D"
    "I+<V)l~89UN+5^Lhagz%lWp<;DrM({1iJ_#D|I3?LI~TZr}YCBUqiu*ytmof+&N|cF+4Ym9YAa&yykij!3y*Oy|!&M%@iWQ1Js%9"
    "oq+ced#qd|d9)SP)^~pj(~qn>^dFOCZbJhhbHY#ScQuStmjuI+hqM)gBnWvgBX5z0naa;GG?zs0NyIqJ29tf6)91>71R_O`1RSRM"
    "U%EP;wN=;31i3YTL0N^W2ot2W&v6uhf2Yug{&i!HKRWa$0q1RyzfBfxsK)0O0%RVe|GaFLf!(Dzu;Jgr!><t1&}^Pp64m#&$0n?3"
    "e>rPpA6Q2le^-FvThgCRI-oY2yHm?`lu2`^Uc-$pE#6@VG%D;YZ^m3@Xl)YiH&J`sDE45#vqU@|uVMo<9NS9l5Lq(ybDTcwWntjx"
    "|8wG7Ut+ymI;LZw|B%+Q0VxNVK6My)X!P!NP<Ix0f;>p6ft<I}&;ZmVC9OOHi`vP)J~@NMq!m;sghyxuTD;Q~;H6nk0o=voTzgq`"
    "k6wbmoVwwBm7;*jVXj(5MC8fyxIetZrksvy2&SbKuMZV!x!Q>nQ<lbk)Uetf9@|#H_h3cQyqK(D0Li9<eCMbD%M9@uQ(z=gctp=}"
    "yG!qm{(YkOy!$iK+h?xbOU^&JsUxkn3+)IzRkhfaJEY}b;cBfXRs^F`lTjvDH??D<K=G)QJs>|TM&wVw0oL&_>ol0K?!tj!#-y!k"
    "1bc28?3R_#W?bZcMuM5Ev&A0EkuV&pPaFnS<n4{@J8xQ@5vF3V<1D=!k~%PpVqYBDtIZIfrx4rEhMIP7y*s5KEor9|$~OkSReTcX"
    "(K68;SMO_I=ObP*1N|gi*-%8dXJS5mb+g-DozKtdCHwENkD}L4-0$pX!4gSQh|H^4Nw!v36o!LlL7c1-9bfvB4~KH;p&D8pC9lXw"
    "u*!^@)NWcq8Pja4lCe%?9}U1IFV^{rZPO_iT<S@x%Z$+2nGJ!KdAO{=x?RW6>T(Y%sbPv$Dd04af!filX=8zg+8dt?e>*_DO8Hsr"
    "h(R8sQa7uCDao}V0(uWqx7&_H;)UI9nRT#5+kgoV@1LrQNc#k5-X;gFTso;0TR(Zc=+9=^;mZv;6h%2L1(lLE=c88Utc0e@S0*fF"
    "QuDb(aJ9YKX|*oeZm;Re=#Q`(!??w{mNK-Uuo?=vP<QmWJEsQNe9?VaVwP2c353d>b7E0!zp<WCpNHC+j%jmb{1b=aQ^2;$nH-5F"
    "F$)@ZSpXV+nzb)JY;tm5SsZd(LYGx!gSM6k)e=<-2M<f?JA4vyo8S+*)D@~$zuak>EO_C?SeG3kG?pE}mQ92;8_Sc$rs#r9BIK#_"
    "1*;;sbpheie@dZ-`fp%i2LB(@<XR+#38~npKYiTr`5um`4~CC+LWLpVu|`K+u_;oYVC#i7(yE_TE^mZ!-Ul0L>LWSAn%+V%Y!1+("
    "ijI-ac8@4+$rR3RjWQ!L=P_QDnl4|4tkG?}RA({I0za{DauWEew)2@Jqyri4u6%tL-I8)2205&p+wHc_mOjL1c8+V^L^e51zg}8>"
    "!>B2?p%yo4(*-XVSb#H5pO1~(ZRazE4Pv=9crx?1ARO@WAOVLzvIJ;xj(}(ND|E|M{rtcT=lQToV4k8syGI9Y2S8;8P6YX8*k?S6"
    "Gh8|E))0MZla2#9If@;pyX)iy<5X->6J;CkH+E4jy2u%w`NXX5YTcEcH+%xZoDm4nD*NQf0jN2L(C1udzClAeg}WorFJ;&CUyvhK"
    "+X<pFvIJUKN$7tj4E+}xMAsuFP-O29or46|Q)v-Lg#(Go%5#_1k0f5*jzdQ!o!hY7$9;wV;z0Bofgt-hD*cD=4;50^ZggdeInbx)"
    "TO`tLkElV@St2~OJgwK}O-ivGP;DS?)S35<+vJA_?vM~qs8S$dwAB-0>*L){*x5UWf%>^bU?B%)^10F-zovBf&34+DPjfb0Yl6>N"
    "9X2Payx>%gz>k-!KxcrGI4U`Kc=|!ArtwC~0vAq!XF7<{2W7$%j)~3e%l9{qyHf_$kTh@0oJla7Pa7YbqcLjoG;crk-+ll0aBT=F"
    "ex=r(hy4f0-aO|R(`<?_=dMM77`3O#{MAT$iMfz}%Cn68frCg?nWDsS!iI<ZgU(;qbYK2wu~m>z{zk=c7^qK;DDlrH!?iRY@eO+G"
    "vap2)?BeBm_?Eb3rD1E|JV&_%4x}EO{9(3dyt(DSsB2#y6RC(O5Pn#Mm_TzS|Nr)Jp2Ssyy=W%8+i~ksBaw(ch7Bjoi1nUoe)3Ar"
    "#I30&UOpxcjNZ9(;ww<1--I&#XRR#rQq!NLF#JX}9#R?MX^3IUgExFLhN!fZy?IDE(Lh>^AUts&fmPzRJ`A?fnKJgdV@I@qn(6h-"
    "0A<^rZL_V69z1O?v2}hzLC*4|J<r;bs^k%c+z+EN!rC|u;exvGV+B0*3U-yAe8J%;xM)*>(-+b4h(QkqHK3DJZK_b=QS7WPbwdH;"
    "mJYQEQd;1uY<M5TVdJ~{NH-1CPf%ItMbVJi4+l2coB&|eEHG--@sXbAi@JZH7%Sp;TgRiM({#sc!VsgZ$jSpstH1M_0`n7Fn@*20"
    "11%KaSB>ao3ayiOlG$8G#3NDPmZv2|39!RHZifcVnP6@Kvn;0N9yYZA1G`Qb5yO_#ruBpWg;9AVi8-RP90pwk*BU7ok*Vue0iy}7"
    "zm#k)5R>Ex4(UxM4L;!qPI`T~XUTg+8DCTjN=U&Mg$H59mw^ZXZm`%3PSb575c+73gsmjL2yu6uO9b6&lQo^hd6Dw2phvZpi${Vx"
    "H&7XpM7|}ay=0t!8IdNZy{9pP_Uu)7xBFjf29ATM=Wxo50I3Yx0+!w5v~sbX-CPbt!g>j`?$+$YQ_m%rCj*V-{;9pb>A>U8?wvyr"
    "n@|r1&@Wi0n}>K~w`%fcdECst`8@~{7X+*jE8$HbzF2%VW2dCPU7Vo$)^oeny<Lg*w>?+yB#+yUJ8BWoueE;U6lEsHD;n;kM%_i("
    "b{IeKEI5n;QTsM>ngQ30{$jj52{GsHi4QHUHMgp>w8N3nXBhgyh}qIZ!!;K<P0vMrB2qf=3Hv^+UvZ3Bk%na3KVeRja1-gIfl9YF"
    "-YRvOa`-#08?r0$jo-Tv=X7@^IsH4zWpCRd+WMe}_?v+IU)g5N=i{B%LGl?^4;W*dl%28ahTZ>6okOjIyO7XI@+q50mJ8o5>uTIv"
    "qRCM#D~&~J`swnLk$ogtbp;RINKAsssK1s2-D+jP@{?@cN!zuTh%O3x!)V}P(r#zb9~RZj*XH8#)44$ZSor=<rU*p^&1v$z>mdFf"
    "PGQ<qS@Ki1FCU836U5C&$!C?Ghaxdoy2jd1f#f-&(!D&~A^!cxVvX7Ym@9SV87KYlTJL4|9aBDGs=;o(IgxN2Ti@QWE3-W&j5ZSW"
    "+uBu2l(k$n?-OkIFf-5L2BZ9PEXFyzntqoWTg3a%l)ViQgd>JJWV=Hq>5L3i-Gr2BR%nAL1m$g|A*0$0C4%ivG@`>etLvYOJ1{XS"
    "gWlQ{zuov?=WcENTpXC+l@~wK4O1errB^kfVVN*qDA0p84FO!sMY{H%1^Ya<;0`dEBEdm|lgWf2(o55kxYu&-zDrWr@YR*%B&A7("
    "Z?Z<c9i?-%B8<4ELV=!Db}v^x^6a4^^*=-UM8Edj$ab=Cb*DJum#HhWnDU4aKOP@6v5c=12xWh(w&~XT=!(*_lOli#V$x>wx#ADF"
    "jPg`$Y-}0b31CMHpC#<W-V`Urba6kkW-@7K%rd*j^P>36drgE9icna{i8z!$xQg=+ICLhJo#0-Q6DpOrl4do2rQ-@NP)^z)`vWy0"
    "S@ktRnplv+FW^!OiqwV2li@k<u0Tp40%MC|k1_~6wb4ntEQKRE?>8;FSJ#{feHkWNSWo<QDqkWcI!10(oTq%M)RZdD6uO%iCC4o#"
    "EW9WZOuho$R1(FY5n`pnQ^w;<?5L@*^$)SM5kL8QwVwfz5Mz(yTReWuLWfzExA;8=arV9}TW}+q+4=jFVHo;tMehmu-%6OV7~f<6"
    "C{*F27seZ2W|6gX#}#vEvU3uan1J##!$$zg;ZngzaXcS^p$K_w%KWUHpH)~i_1dmm!@`UReSz8^;@<OS*MdiKTN(kS-B(W?!|gql"
    "dHvz%k4$Z=w9=K&(DzEz_{BRNyNrVBD@NpLUz>zpKDAsJ7vR%52*ha>?dP|k{h|rdxK}z_#(+5CIka#lC_Txp5oQ0VdJMjc{^p}9"
    "eXrx8y5+2Qp3Cy5It(426=QhWt<h04cg@5tm{E|ocUlcT`zPq<MUNp7A$SB$E116*k#3)x6#t;Yk)Z&P?}={)_fB79h#`zwB3-U7"
    "lfE9KWQBWP6j1XgcY5Z!Ws_7u41o8c3doCCtY6k`VAbqtIx7~yxOlJ@kZtg$SK{-1ilfe)Ubj)6Z_W9K;&JktS(x391k*SSET#OS"
    "i|~Wj1qs-~e&<@|<ss@7tbX5u4L6#llRW;Qf>X5?VD8PNgl60y-87Ky{zKMjn=~5rGxW|wuY2;-&AT1bxKoduR?D_Rtw7daa0~DH"
    "8P=9vu4V3=u^73>jFmJ$?vGb0a|TF;AtoBQUwu3&zBY&ip?=DhUjU=@avig1t<%+g3>Y~q!-s!6Q9T`2?G6B~?1^>Cz*6PE$JB_P"
    "oN=HlVZ-gF<^%u9<R8H%5?BLI-AB{rd`NOf*R;-ub5~Ez&37`bD&ABNDb^2y6Iv7q%lKhrtZ!`t4QQqn9&PKkVMuV6Mh;v?BDLZ1"
    "Lq)p9)^~W}@lP2SP7-v}V2t>b=f&7yh`#>FXt4*HQK)}-UhaOp;W*6TWUftHGI%WQ2Ge;NJe?9BJ(#~RGj0E-utAZT!j(Fv7{GfX"
    "8eaW=0|r{Pwb1siIkJi&xsb*T>@M<EbFa*&iyZPdA*<Br<&bekhUj`8XzbJ(8sf2=kF+34S$Lg|97(b3gcGwoLX_4i&U1X}dsq&~"
    "m@>v4vQ_Mm_J3%<w{1Uh7vX-eMA_<!b}c}GqoYpv$iu<R{z%M;b=!NwoHsKOb1GZ9^5%e2kIs-AULDS0!=4^M=JaPi&Bsc$xUqD~"
    "#V358e319J!|aDPgz&&LR>+j3@f0jQo|jy{tEXh_Op)M$c)Y92XMgM1D4jB26zqr=$VOi8wL`=5-n3aJSr#UD8*6<p+z|(XqCGE5"
    "ixh&+&!-r%M4cJ%H@^~;)%+b}ZQ!i@R**ZtKQZ3*L}73(@Bs2bVC9&rRjY?`p7qK&YW=_{uTaAS*8GpA`=~Xn9zpx}YSsOb`Q9fS"
    "8w&X%E505t+bW@|GHcLYaZCks&xJ+{pzMODVJHtf9yD!Zx}u|~+Cn>Q4Su#57WFfuIj~ZIoUo@W485RlQAj<aq=k0?M_E~c_tCCt"
    "V<&te+S<k^Gp~$*A)-CTOnssMW4uL&Y`~hd2^TE!=`0$0pae^W7U5C7^+Xr{e#`sVRZn2|Gi*DybM~%AVZNY%Bu6!xnz6g*Lp`wN"
    "^oqdSAYCn4#|1XjkXyUqRg9d10!1`2BSs%zKp1F7MD|p7?*k^atZ!N?FHM8t&_u6G{fhx$d@L|s0rt)#CgjIRpBxFaCep@`kA)6v"
    "4Kgr$+OpI5T+*RuqT*4*qf}5j4#z0u@rjIgPe%vMTCHLtYRVzZ=@C&XPsN^|*N~+3lWjx;jvH%U-CJQSV4-rn#;jP~opsO|P%GS|"
    "xK*+2rJK~`%AL;>FWqn#iTbkLHj0owSPxb}3UuK?O6n8(irAqQ7ct+;riw2YqY}MKb94ZalKJ_M#$_+VNIxHCuEC-R^q29+Qi*`e"
    "W3vPI%yM2%UfI9MgdIsXXf39@gR{A`F1sf-yu{Z5fqy-IbzQ?$%+xl%X;5=mqytn0%1<S6GARY$NVAR=FbS>+Nm%YBpna53m6RZ&"
    "BVw;R^iHC(*Q~am@t3P*cX2gX!}^S`vsp*EnOESb{5EB3$BUB4DXN@UGJ>pSy^AxdOGa{M$;i4RGkrv?e0XZ8;EK(A1o$cIADzBI"
    "UO2&j_Aegrvb8pI3eaYnSGUU2g=RUg$dG0}?gE}M<!1~Fdb&i2&zaD7?%6CB@tQ9^N{Xi*DZLpo79x;>D67_Hi&8+qpo%=OtBc_#"
    "jG5<AL+EXZ*vyZ8s?;AhSJp^3e4`u|%4h7s^QillIi!1mbl=82Y>aIxMJ#~Ib3fXJE%5ch+my0JiB{HXRKPHJhNBWJB%TnQrImXC"
    "@oxAplKQtGKOj|&QE9qZz+Wooglg7ISkwDh(Ak>XLF%?@wpoOj>ZU5T>>Oco0T{f^#*J-927c6rQhuJZ6$?0Er{B*VS5W;#op1p8"
    "#|(Ge>Yn{CZ{K$Jlml%RPAj#^`0Ih>P*6ET-Zke*>lZi3-kW796SQ6wDcu|^Szq-;8eO8o1Zb<SnT1IGvaemdl|(OQ0IbDL8h7?u"
    "OW1brfflR=AG{&>Kik)@tVD3~WfS6snsIRV`JBin<WsSPa0F4exT>afs~C({GLu(}ktVvfFe1IAX02;NN_bRLFX^&k+=Cr_X1t+J"
    "(|Uz<XpDinw+%sAlVSbkN_>hh5KI=M3Isf3*c;+0x7@Tdsvgjy#a%pyK8UnFv2U7`wxS*`WMlSgy~R`>b9Eg1n+ocG1ENu*kh3uC"
    "&fHio?8vfB+bp#*FSLk-zC6q~rP72TQB_KF0pK1SZcs19N5dRp7mD^wL;u>54g-c?c<v^sey(dpUa9dx-mm8Sh?Vt0ocViQDIaUN"
    ";SRer5Z;1OYa2+TU+92UJ*I*Dk)yR1@&0Zk)#XkEsGmMcdZcCSNQH8xrK7{mMn&lcx{+@_RF$HCpG%y#nzk+-)$UE)Heb?}mA+?e"
    "F3}`dS^U;Sa)tDn9T!hBozWNCy{D4uQ>$l*(@a7OP(z)Po4ImG&naQPv~o*6SG}<d><TueuNa{Hdc}3cbEXf_W3DdKxpeAWf6b9b"
    "Y7b{awJ|bOLNFCf!2(RGOr#(|Zv3jD26A_60N=n5R$|7cpSXH)yWM{F73=j8???8Lhvlh$77upmsCy^~WhUf>#Y&WRD#jT(Gn8q8"
    "9d}qTi70?8)4x)H{&_S4=8<^Vf50`&5K<P*P=d)}J53qx!ssAf9wbkyO|lsvdNLp3^_BEsgG$TRijl{60ha)5^HQvqe>oueaUxTF"
    "YiS71nepPNddY~#==kEK<3kQoKd0T{s2;v^)J;Ab`mYXoh+K?DY!qV68<TVc@-YI+Gf*OUPz8N<o;8VOIS&tZ4#)1se3DY9l?`<3"
    "f?Q|h*W32Ff>-Z1E7NTpe_;3#mP@I#QIH+OkoD}rsRyk^pTa>2DrOlWgmHXpcDUjqJ1?K<sR?WUGD0}tBN*|ie!q0o0R>ZNMp?fj"
    "1}?O3Q3gPSPTn1PP;<4g5d!L~RP3$;J>-~|#ryAt<VxZHXJm$EJ)$~Ix}H92I@;Soq7lRJl7|Av+-fm@MPjzPX`z|d&M0L*@?L^-"
    "eKM>ZqNJ7I<0_`IA9$xpw|oqV#=#OM62bNDau*m$T11M`h+bH<Tw@Ng2bMOClJKtLL_?Qvv-gXSg#qwGm$avf5x8wY{*0rUlLn%b"
    "E)H>dOwuz*jjdRXF`gv$U>5(1A;8577cH+iM{ZF^wroYJhMlG(W@|kq4ah9Rh5+C&>+!&4w9Jo^m8=l4k8;bn21Xfj`@c<=yfhU2"
    "O^G1vr?kk}&QQtzsVLgogBi^DVal_^)30J896VGAi9}a5B^bx=MV5qixdMWm)|LONg1K`UeSTs1T%j8uY;d<e>P>BkL6>~B&fhYY"
    "sM6kZ2U8Wb?>UZNHMolBrH)+`P117l1G;oMqoh{_$pxoxh&nc}rnAmsEa*zJ*G@gL%9P$n`>r#Y@RPw_0%B=QO@!1*WzaE53Dev5"
    "{Q#xM)Si9qh)Gq`xeR}<PK+k8=5D)304%PhjJd@QXqu0;bGs(a7v)~*aGEh$N^a{D1kS`VZBfDmnKRQ?(es#Y?fSmTxOl88lI7=f"
    "R+QfgoJ*A!i&430>`OPmaB3#!lQ9hbG3vV`RY>>PkU-#0BZFunyj-@A3WRjT;U({FAWakGlbziNb>R!8VvwPI79~yWdO&|PLiT)="
    "8iDVzu%#98zM)@N2SU0fr^tO!WY_0DA#yac@~}Ymn1Ec_;XL7?x{+uWA7L=EloVw%R`Y=dh4W|VgdH44*wl=GjGGilz-tvr;0}CT"
    "0`>vq4v6Lv>PvD+{ZsBmuya8rc>64?gvKZWJ=rke#|`yya{-Vf%GKKC)LN-Uf)*|meQ(bj>U2h|HM;&{9IbwV)FHgeS*spM{6_o}"
    "OEjm-DKwqoel;6fice5>bTofxi>(QWych%tH-@Cp<_Hw`GzJz6$wk$rPYvX(4J_jqL`Oi54!E@Dx(CyxiqAd80Om(wEb$wX<iRB+"
    "#Yp#yp~nb!21e!#u+kFcB#>wPV9%-{E%8P~TN23`X`87wxvIrqw=juZ0rBbIPF<(T@mM#_J|Zq`!%N&x`|#Lx9pCE0>s{)$I7y}v"
    "_tFOQuJyK<cXqqO#Zfu|ANWa=8e8UkkjxGjhcg7*h~*BZBwEJ4^7Sa8Uge2@26XrOVPbG3+PW>cpWd%h0SBLCVz_g@7zck$^)>^b"
    "X*nnGf_GrpDey@$93O10+)7nK1pLBSrtW`IzB7QvE`7P-jjw{14|Z9Y;nzuxWLNbaU25DE>D$W33bUo{S3d5iG5+k2?UKg)Ge6g%"
    "(*CKXxY=227Qk%>!|y4|&#P=(wiE@i0d`q;zd-;%Fw(;6sgpxH3`v0ERkq6(y)~qHYh~Y|vu4x@0Z8&Y$nN8Y8%V)i0z4eq#pFpp"
    "1;|;8>*y@z&tFxeMcjh=Vr7zd)sM;^bodUdNsyEk?1xY#e`shF$Qt|PKoR#eX0|(c173g1C9;dbq&yp#Vyd5WqJUTTy2oFzS?326"
    "wsrU($)dxaK~=1!wFljC-XhGCa9yCs`tVtcdGKwA5T3$-ATKPa=ODs(Q`IGa{Vfb!(t?JM^+W5ivwB^KM1l#$a_KI}ct<35I62^F"
    "JK4Ypsl|^eR=o2Y#<MLE182^b?qFtG8cEOHkd)>3ml#QP)@e=FD;K^=vnRnMg$!c(d?|;lf3vu>o*dEmo$6sf00dIsN61WQb|PL<"
    "+uDh0L13L}b8Yj;S|6S2rFm`<A7Y#H#tim}nUgNXV%5Y)V{mdPBcywbWP=i@(^pY%ykR!=?1oFKATI+<kirdKbrX}B#-VDT&sBL*"
    "Q{dws`6nOkM;Atu%7OAM#sI1kml+H<<{G_J^JG3edT23REpKsZ-c0!WdTi&YR4}DCvzZ*!`Xg_ZS1IpaG1uAWH!C&mCvuuxlj*0A"
    "YWXb#+>c3`Ys@|jYk5@lre>XbpvKL*F%;J0Jk#I_cn>y?IK82H1qNAv6zl(e79hQYlL1M6Xs@8TY}B<oG~!`H!vEnrkqwf{mL6++"
    "F2EOOT0KQw6>3Msw=mYPyF~|G;<_c8lApe9v`!XIgg>3N>XcqK8U>yN0l^;W`)K&jZ4OTqG|tRlr));>8f9^oPE3bg#N){P&FG12"
    "Y$pyHtM?v?v>y!Za}Z}POZhr+(Y9Ci#>KZL3PqipW99@DTM5guxtFE9<>ZoSC7xgsg3f7ncY!wIZmm)-z{%#N=Mt>^&QCXK+a`YB"
    "(E5XOo?$GjtrIciPHqi@@AC?7)T(Gc@W5@G?^xEUHyB}IJ+*EX1_%Tjyq@^k%q65|5*$vRz1Rh<2(nu9MKmoH28#V==lt#D%Gamr"
    "Ql%j&LTu&|kMU2-SA&P&=EJ_^EAdxwdl7}7OaFvrbh=8yh?uU`By>AW(TbI$(g^OfX244l_Rz$%lCtFCmM1rmYw?D#*0u&|7q$*G"
    "yd=6DF_x$|E5Qf_#D%W4-BKF&VjKv+e2J#A;>EQXd(;oP5>dpfWsaR4vII#cVz_;mq!c7g_8D=bM+FaUeA3}2*E@<oiJS?e<TlTY"
    "O2}Sr?PE2=I4W`!Q8ThRrp=%>7_v)+2#D<q^h2J)EeUwWnl-o2VM`5WvLs$}_KrMU2NYkpXmG2WLe&A2?iiBW6h)jNoaJ*J(75L#"
    "!o_Ht@7fP|7IN;9|5{9BMPt0cb7+(a?A;mYWM+%80J}dqen~wmmn%4Y{Nj=*%by69?N3A`++eXrM3KwJ1Z!yMIUuCKZX)KUyi>o%"
    "L~-f&?=hz6uh#|24dzp-z30;{a-TZQiUS$cBL*J1gAV9b%@VqNFW=uqi^ont$1YOM_d0=rULhJUd9Mg9P0WmFdNwacmKS?}Q;p$_"
    "EwU7GZ6ij<SUEcwHE7weWxaMfj99WWz8dim)4)@UIvAhz{&BN+^q#_b_Jyfuh9Dv9b7(uuAZOsndL$@VUx+%tD@RZoimY9U)9;V7"
    "L!Y=eUTP5o=MXz_l>N)P5|+m_18UXH<0`Pk$3>J*W?{$}7neyogAhXq=MzuXoGjz4x{St)-C&ftsgE&YL~pQBOX*!|EkP`YA}>km"
    "s1u`hcHUe+T2(g*Iy=ZSW(bp_DM%2b1#Ld7>CLq4glT^N#kMa?(gAWCI~bVlaOrO$ZsOH|v=i;Q2zqg1qYXE73$8&SUc!T?%+jw`"
    "h~HKy7YyXsdg5q`F^E{fv^k~Dy0L0F;rg>FslTD-lpbTt&rho&7NhwabB^~nY4!~Ej;eGEEOBqboIj0VRyWkoU2mZd9PPmdUbqOR"
    "v{~hcbXW<tj@`W}aFE)yN!^yYU-ZH$E9H4CdY2zkdFh9$`mX#JPz|H~Xx(v*q4A<}Z%P{yF4&18(;3684HnaTj21@6X7-)4i0a?7"
    "V=mXuE>0SFtw8A&J1~zL^+e|_`9!GHg2WhN`<oxH0;pf^uOIQ3Z}vdHUnLtk4**yWldV|!HCrC+_1GSm$hmtXi8&@O*%AScV0ON`"
    "q5{EVYW*Oyce@UkBaVfG@KHVBN{@u>Q7^Mou@%HHI=L`u1_JSl;SmapW0pU*j5}=CZ_6&~C}f}WVUg5v%1y{RUiIYAcll%L`FpQ1"
    "n(!CQm8QU^;5aHRB;5Fvc1>F4hml$uui;uq2z$JTLlKX&?ir!H&r)E!`pfwV2-d*Nm*GO5z;lqUz{DBFK#R_XYFl=DSqs$U@hR@!"
    "6VX%Qe>dj`lX!@fR^<njZXy?H;{)?Xs5m&?n>x`85zZ7W5J1_Uf)4M_2ahQg&n2E|HL$n>$P7v3Yov85zH{JmrS@=Ur8vv{7n-n("
    "jMw+=rP@Rg^NGe$JOu|Z6VDD-Pu>g==gPsb1~&=My(rlMeE9=-pi_i@7YIr`P<mzqj_b>5dXsYqUjw1BZUxIMwh9$0Vx-p?@=U*N"
    "IFwNjwht!g<!E1`Z?IG2V?%hK%uEYdItyV!BaWM<l4;xv4FA@1Bg4kzLK<$lz1BE`7Mely<N_ujFOOKIMm7MFSiMUfKjitG8!V+_"
    "N8@PJMMafp`Xt}~5Wfx7I7#CY#XtE$FVBd)wbQ!QG5EtXL^kBiJlE_QOs1@+Z>Z=N(xiomz1S9h{)duS7YXU%wH3kRH({RC@L*W?"
    "n^c;7^ULLuDson~!bSJB+AGvJTg8V?&1pxR=T+IN7~Sh$oQ>MUZ>Vw9wHdmx?P%(gic00~lYwBqioWU5dU>GiwPK3$Qe7LtgR_Ji"
    "fW{g<Qt94K9SgBrRI+Z&o^<#z#T9FWo+M7_*cpgPrD>VI_4Nb9TaV=bTylxQ5g+@IV)7myWVOB0AU4f8(iJ{{{)Xk95rB;guP!VO"
    "oV`tlthYQ>P;@v^43eU34Et2Kd+GvR%Jemur>f(=K_?1vfmDK1BiV3BBtuzM1d=Y|9(XOVX~JGs!-6o0A~S>XVz~Bqy-og`L1UJK"
    "VLoociI);erd^hW<)ZJdeLcs9^ZF$<KP@mhtS(%4$f<rtmSkf{1jqK-Bb8`@k4~CTB`+671(sjS8gM*EgoAMkL(o6YxNpraL&;(z"
    "XONPj-dr~ZKR<h66;TsGR}3I5=<dzh)4#{L!15BbLDP8n=EE*fBP^15A4bHX8dro7%T8@f%?GR9*0f#coK#z1_B7>krmS&+Ss`?i"
    "euFVy1G3)%t*$jXS||&TGDKjGB{>8qVz51CBjQ%i2&c9=)X&Fb>{M5O@zd8id0vY+t9L)lzAj(FUxS5;>-oSt)7m0tvw*ciU*$C`"
    "o0*BL5o!A(|7;+Tm|_W*R8#<70tp6y8J?5UA^i2T|11~{hh%dBn<P_|)oMwOJ%qv}JF@r8{)Am*M<eP6l1y@lCc;9I-RDI5(5<#R"
    "iWr)FDmG98Zm;#l&6$FP36e!21Xqgjx3AmS>+zoiB-~~hJ&CAltSINu=KQITz4@5vkb(4TEnEOD#&Q0D3&d|`p*&Y$y7CyzcfzaQ"
    "=PuYIG;-*<z@E9n-M|L9%K>zL`D4gFr@c1*-7N3<n}ARJ;2sw865KV=#DQJ9+R;vTA>Au9LdO_i48WW41*I<WD~1#gp&pC1ceQ;M"
    "kH{^dBFW%Pe{sgUX`c{brk#_^Y9GtLDEDq?{c(%IK#SD*=413%Br1teS>hk2v^xLvYr430Lj4Cg&@QWP<y~K*O~_s^5BAH_aCeUU"
    "W}>0T93o0;s?uUf+=o*du6G}Vjbn@k@<99Yo}ZO&<Tz0?*}i6(`@M#fcl&b9zA~2KtH90^6ixjDlNy>Uo<q<%m^*#<FCl)g>yYXp"
    "d{G3ih*kG|x?2$}1&OHfYIl|n#0-Eo#hR)Pd_MI+A<De8fA$v#Pd^a)JBG{x7K4~9b(1^{&;IR6AMkqC2oM0ui)q#)+;gVtc2=l6"
    "0Wc`pIyn(cMVNqmn~^g}sJaA2{B?<qKDZU#ozO$YzMw>`<avfQGB47vW^?w<h^dBqM6#P8pm|3S8124=og8fVx0NjtqzAM>Khv<-"
    "pd|!<n38m~BD-^(ZQGbTh<*IY&XoqvAjH#1UZ|TIvbGd~1scIcp{X^h=fU@~bdBW-{)h$d9|~S}X)Ax*x;rj!NZ>q|T)i6e9{$f+"
    "Ll|O!GzwQ}yYZn!lc#+TL|l=EBgBEt*?(PU>!_WK2Qv8p*Y0e0A+EDghys!4sGHJCKAm3y6VkrU0D`r?rr33ApJ~k8#)k2~TM#08"
    "uAMWh+6-sIAfcBE<FE2WHBcoUpMbkx2YdBzaSxM)=nGom{n02n3iyUEY2H>#{cI=iUfeHp7kl%qr3<!YW`#vM1B8s)1+pn(re~F~"
    "!;bj(wxxBLcjz*7ij3@B(@+xr1@BEkQ4E^Un^Mq&|CWDS^?Q);bTaCLcF_+OK`vAJ%FLmwkNU0>#pB6BuccCHuZ0)P^$P01_CO|*"
    "pf}daNf8RorL3J&2VRPWGF9n3sOz93Z(fI%yn4c*L_fcuN9NLu2WgD0yS>}dE5pz?@p>kaVEpYj*nk!dHuU-pH&1tPB;M~PqAor="
    "nN>f1v#S6kU{~#%Bqjq?e&h^Y4~Hc_*~OaP{TJE~Hqf2FYvz3~oh*0WY~fO#Ah9(1T@+W4%3@UGvCumqeVe&V?N(mBV3{Du57Wj3"
    "*W5wm?8xwA6+sHl0#btv=!YDCdbg`(0I`cH;)VpSL)?!V^C5aiB=RFDXqM0+=Sg82E<}0geVx3mHSVa1ybbdER?iRabTX$J4iW93"
    "bxID&r7C@(sQ6n+Li_E(AROq{)mXBKfIm{$6H7|-mn6pJe-YGD;cp@XV7x_AR|F~v9u^NUH-^V%e@88}C?t%2_ExlzfAZbcxbs=P"
    "(H9_<W0dr=BIU*aRm#>9_q=hnzjY}*4UG|A3}8G8)$v(6@JjXC^Mjh=ZsA#`njBB7i^*<Pnjl91)q;KP6=W_X`=R*D_RUQlBdx`M"
    "DX(x0881gYd1DaUEnc_+e!I)~ML6PQy^Q-EAFl&8cS>b<Svjzb>orfVjz1rCV3IjOxZ54dT&hyB8nJivG=X)eM@6PHf1x#e>7CJE"
    "%GE&*p0ES%7_O$(?2BTSc~Os&gQv4@A~4I)Q75ReQ(v&kMXk20XKX};`vEhvvSMiQ1qX3vNcnaS#e3$2JXTE*^cf+fH%v`$c4pxb"
    "Y5x1_ok;vIIs_ldDZ~it!Sm2Z2G#v%?-2W-%p;9gSaCMPny*bOX(8MKv>j74?bYzR#%t!Q_<L()d*kc>xI5}ycI+zbOU7xXaQre2"
    "#TS0o#B}B|+dS`T1*i%U{CgB%7C16IDO5Pir3%{~SN82-yjV<z_LxqdHL{cT=9@ljI-6T+1Xv<br|^E5#Smndg$RguC>sIEo89bZ"
    "51dm<YSPb%nb846@B;)GQ#y3GiL>;+rV~MsQQN7l>bgRFRv331ekKYG1NmTG>c)(N`Uuu_g2od+IK{ke=o-M6s&(6brE4U2BM!IX"
    "&Vluv;C^rrpH-2U-SJTqXT26zS7{$_2>wdSlY5$pzOI11j_irQ1=iCFVru3Q)E#;LI&M}>BjvUhMW5I#;G94{H3Y;LTeQF8CwGg?"
    "8=qb=!4W?MVYIOl%zfyC3dhqkkZjEl6m=n0X&N@;I2BRXcvp=Y;uxSyn}&A3$!;n{7Cxqh2FqgjcF3j79ALns&b`f>M+1Cs9zWG%"
    "(^KSmt1^ors)O60m0~+7h>>)aXV6w#L2~tr5v6YSvqY%G^?YI5iMn`)g7o$eZ8ef>wnbF+pB|1g)B4O6+iH>NKV8mGglGdPOzxY3"
    "BO&!8_>9QgqG57J@dce3xz@;wy0_igK)AUo$@r}V**)ED#aqUSv8uvA=vVtlBf?6W{Mj5go~9_@v*+vcQgfw2u0~O(!}i;izA=Z^"
    "r;J}BVgi&#xzE*Q0bCha7*XZn0<MktjB6^%clP~Ur(iqElusT{8w93~>@r-l)UhsEtYWCT8XGcS^cI%00+izXdC&n?rnEsO@Lnt+"
    "Pk#fD3hP|fI@LhX<I$=o=x?ojC5htw{g~7}pw3Ru3Hn9tNI5_ba2V+nrCM3rGK8axwys)eXI&uSls{>^sxu4Eteqwhsv}s5X_F?J"
    "KO;4f(4&_WMR({WtZDJt!EaUkY+c7gp%<g9`Pd58SYmgqBykN18N1q3Dy{0YDsiG@P0#8WHL4fN^x4}>FrJ3sB&G^9mDTb()Hm8P"
    "tu%c~msx+N*n(iSqvwC285O9Dh4Wf{okJ+?a-7M<=5oGdH_oQ%YBa*{)FCdIEe6WIPss?43Zcppi7vVDfIL1BjLQ!C`7SfejKV8$"
    "qkx24s%PSx5xh~K6-45qQrk8{wF*&8vY3D$>!oG*d|)lF&sX?fAOedlI~8)h^lO#d;ivTzUIK&C;*yh;GNJt9Fy+GJ!D(B;94Apk"
    "k<FO~hw-2+HV)U}NPDR}sAK}~<$PAiU#$EM%h0XJW%@8CB4J`xD_|k}W0A;byJ#bOe6(d5%{VKn#&^fKQN$D`q9;U>s$oy@Xsed`"
    "H!oLK+bU%^9(f1j{}~2>0=W-xo=S(vxl&%N3M2&n9T%V@{Z&Evwg+E`*pbeIGtfB``$8}9Av>9);6H8GT6)N5RH|{JV-28a82yyS"
    "@-*S!;O9@kzTSHT53v=yowSVyHV4hUkI#bgvc9WUyh*QwqvhJVjD0t2EqN_ItYE`?4ax0R`}&t;<`Vg7!+oxqj4-V2iJ;Vqf>tAe"
    "KA!2?rkre+EUs4t*J_sMOa#ommy0*IISZKLWh~JP3QdzA-k8g2a1wbXk9os}{#32lJhy8>3cZ{3%rKlA{X=^|?j$4TX5}51{|(`G"
    "@9CL3Zmrg$qYjBzLBn-M)1Ua}tC0(}Wh?w^a5c@xWxiPcMdI#3nQKgACtL$KM*@gor>65j>uW2O5Z#taCynuv9is$zU&Aa#*~l?s"
    "V0*8PCyd$pK8YR9p5njCMRDU`FkTy~UD}5=aJ*&K1H)CWBiCevc-vZLKvxob>GT8dE7%*q+mR;Ze@Q$q)qbDPywm!Z4ET!VKyIqz"
    "zC6jXHo`>vV2fy|(C8Uynx*Au`TWMYwXSMNy^7!cSy;U4q;SMf%&-`bN7m6Vsi0*!v;|QK9MN>X<TD0cDlOr?AFYwTmYnHz?JCij"
    "(8%;{QJtr6>S_5C3bC)rGSk6?U8E?<ND;W%8(ze!UFLWb6iDZmtG-dM*fzbZy%%q<buKsr`_W$vvx`JY*J|gjO*DD`9s2kuKc)0?"
    "%Z~JZrnJZQOe6L6W)mHsL|d5?9z6oF^h*KEbJBh#PT96=JMCVvP^hm$Ndc(f3W+7*q_U9mgCo-&sNV7ZC*l6d1^F0Hjp2Ts`0Zds"
    "+GL!DCyq%9%ohE@|NAu1N#c*+*hoYLoFS)d`sbU*;L3zkEDPNnuJ<`8z(d??#`zDVXUGH+u=rCe?Kqcd=w!RMw7P2Nrij=dR4kFk"
    "gZ%vVH*Tn!dNi6T%JxBj(lODOXS3Vci>{s<juZRgN^0#4iuJluQxFdD*vkltb(;&uw7$K;>7W2PAH~i5Dsj-F@wmFbV?s^b`QaB$"
    "k;|3U!D#S&o%-$;UyE)${2X8sU>u9J8@zgLZ?wFgw-MZn<WaxVKA1#1n|i{+c7L_z<YY+RhI=zG6B3%{^n`7VqATGbh&S>Ntxs6}"
    ")3G?odK?D4G|#SeTN8lhjN{DB%pt2D+Ig)1$8|jA3*4zNq8TLS{YzZ+b5E3`iED3=tO|j9fy((H$Rj}7X_xX;Oz52u<%OEF48|T*"
    "JSNk2^r+tLd?kD$hrpB6=LymdsB5(eC%QG{xJ$?c&5y|-PQCK|Cs{RG0Td&`vYXk=wYa>(!AG@||2<>JYlK)0_|w!qMaacmSh1`L"
    "&QZu7jl7vApi?Iryxifo`MY^EeF&qHlazODrBp<za%`96Jy9R4y@6xVk(U{J$_%X~X8}AO6_<UW(C;@U#boSW^9vX0;?`{3@_ZB<"
    "%w!1h5VAm8vwQ@RN%wqtxmaw$Rgg){*#hga8fv4-p?qZzRJr#m6pb>yVjyjn)wEg<YdI>@$w3J(eay=3anNqkzHIHB2Q1Yy90Z~B"
    "^MXg@E;X|VvZ!mY|C6S+)Vi(oa>GWDb=zTVLo#BQrPx%GVaCKF=6x#4?#LtlU2Ut~LEiXPCu7Dl&E#|beZ~|^$Ym}%sc|pEFj@G^"
    "oN5coSfVzn76EJuOx#A)kzZSI32C3B-mC#pR;U~8qf>U1rna7M`HAQ`!imaFo`u9*f0X{bSiPY!{Tk6`bQjrU_A*`93O%Gg{q+cU"
    "ElYGrK_}Er7z6KSQ~ycjfIW!(YKc^bUDT-h4avf$50#WW!tl6-)C>s<RN??!nR(NQfQfBC!}q<B8~#N@PP6?p(f0v5J!J8m$-wHn"
    "^Zie+LhD)T$0NFsmwz72f>1~pwngt^!sX)|89u|uKH(2NZ@~+%Z&Te1qsWpuEagf3l06~hc`*(CTGhfoE3yZ46Pb?Hm*dN`VYvFF"
    "Z=*pf6It>53=j5sfYar$Y&&qqYNpQ?2phz6ZIkZNS<MbHs|sJqbO-ke`|HS!0k<7YnsuoVSmvK{dLT4H9Gpv%7+VbGm9W^$T)iSc"
    "fwan)jxQO*-KtidnIzJ|ByqM+8_bW2giDvz+-$TW46UxG9NS3H(v^qSpQcU%Bq;O^3=wK$H#$W&M_oLq7-)nA(h@H-fZ0!EUEb*p"
    "bzFITx%qyw6Ny-kuOYT@gJ3Cv7ByKeFgB3W@eWDxiWu&g3N#^Ma;JYP25K*sz4WZ4mx;8eC}Oy61ZvMj`-ttnBHO(&=`9Kk&ywtl"
    "&stRteSw$AL<>ybPt#mv?gSmC6svfV;$L0OE@7sV$%R@uF<y3Ixk4?a#E^*j(<ii{<4ry<iE(#fy`Fp=k`x7p3r4dX!`8IpXKJzR"
    "uvlO7)nY@d-Z8&Tc8qZu|G`7b14o%iEeBk05|!f<^!<|%eVt0heRi**f@aq&<Xc2pgGuN3ircXU@hx@&TwI&6Gb(M(fz_X3&dbz;"
    "m;!yVIfQI!!Sow4fk?lyK7=PcmK=ywjz$5E?Yd@RcIq;GqCoJoEyD&XKg-jDtFA!mSN@?C--}4%)UGhp#<pq43Y>Gyft|I%Bb#IP"
    "nLnTGRZ5jhem1ZyS<6{YEGuqy!gI@m^xLspbcQt%9H#nN$%aq%J;k)xu=}H34grXo96tJ}2~1$#eo6Jd(zPB5_;1Yv3tdimZV?Y<"
    "!KTW6FeSBAGEF`&E2-zJng@D$V5Nf)E7veVId2=Pl*g9_*Wq<Vl)dtx4G(AjcG9b=1{BOD6sMUZ<lKrYQ6AO6Ube8ycou>9$l+0N"
    "b0M6T!_<@dvL^U+OyAX^<Rc@F$1Jh?pSZ*uy<Sj<*n!9cU$BafSx&?uS}Xy~RurroJD;|w*R)<=2(|e8$)qo092Vic-TqzLxD$1D"
    "p2sKSlt>^hboLTz^XmHCL|Cz1gu()ZOStfD`l>!(mmeqeKzy3|;G<eP%+(YE^NCiD&*<eyN3!(YI6qn><~%J-rBQR#GB<XMMF-s6"
    "%$CM?`+#IC0z=G|0QVlmCU>P<Wh}Q?uD5SNKQ$V^(7<0um~R+W0W0{qMHJe!yvgNkFaSZ1Nc!w!l4_ou5Xb|l33Q>vXCtyWOO}sS"
    "LeCdVu;!E7cM7aRj2s>Yg&#9sGHieWYXSjW8}?V2c#@!ET&tv`Z?W>wun*tsgj7lp%3e{@GlRYg?Dih&+DR~!^8pJ0%)!`DA2fq!"
    "x$>h_geuRT(Z0kYlI7)&I@i&YRq%4AM`7gSdSiH_gbpCxD(aH=ll4<LxO`R=z&g7GWBT%RkDXsFDaMZ~Y5KG!$MuVCwor3qR1=%e"
    "z|2DfW`jy-+crRl&kA|<0kZ8xqzf2GA`>SAS#mZD1;L~Z0o%%OdX4xbCCH0l-zk^Nk%al(WG_9&nb-+&yA?e{R@|kfhrgmXU%_}J"
    "{Stjy%sm^3Y(ptW_FH|yxlvG$-kF=X6dZ5KQVE_jq0;AcMR_G|xIPFa|7c^6CWR^-Ds6<v!``sZ2@y<?Tz);YtL#KdB@ICfNHDkl"
    "&8*iC7I`IsNu50?pKqa+aJ(9HgA3!c`>6^?AReaz5n!bXu{E+yT-^MVQerE%z}IWb%Pls}Br{PVDX;`3n`Wu7Wxb{^)t!mAr6+E("
    "1D-RdR-S1r%`!9J_Aiok#3BG0S<@nXqknW(e<(f7NpqKBGDpP{ZG{MzmTi1PUy-^7%?&2U%PIGbO3h9Nx(c}YxaI-(y9$)rkIf(n"
    "Z1U2w8hU0EGb0;;S^^%^DGqKjm+S_C5}R!YWS26TW%>Jj0fJZpfff*!X6(AowZp_&;w(HIqfKzBxUhGNqTB)ugMC|Br9gP|FD>aK"
    "KBJns{X?<hY$obJ8{K{Z7lxD4k%ddm`UwdBOshGkEyFns&{T<S_BL;SDYmln%g1_aklT)0hfp>L6W}37chKdWshr^uC`=~w`9AIY"
    "csCX$^-ha2)LziH$~k^{f^Q<>*nJRXxT^_OUW$)o2L<=(pPQkkbKSC74I$CB!pC0`lD~{CTx`=={Mi>FR@JBG{<rO{lQZ;#_VI}h"
    "XqY>Or9+wUzswTHLK^H3j`w4Z{%k+CJH?t^Zjb*EDXAe{Qa&ew_`^dXvi7FITk#oPuIQjfnSpmoP>FpK`+<azIDp%ZtscM#c<~(i"
    "fW2c{D=Eru?Jo`IsVIZgHyOuZO5cqoQ}t;y!~J`MroA|fERaaX?h44Y(075QCH(m6I?<2aozJw1gG1EkA!B}{6&a_9{~jRjxbqIf"
    "4N3p7)Pc2QS|JjfF=eJgW}5w_UQd4MXn5C+Hao`bm=4x{p|!qTW0=$B$;$Gc;cPj!1lE{bTAxnt77b2-rhv2rVb0;Q7QB^7<yByd"
    "vvK0^naNiroMXbsL_Z|;oFhq^0$Qv0E4)$O$b|#WuMn(Sk{oSrXWLF*dg$^yZmWFeG5@16lWe9jh+z52$!8&w=A|R{3qY9w{VE9>"
    "ptJn<fGhajD4tiKc*`Tg%80?7BDF$i1Ja2T(ltnQnHU@j)QxHz!VSoo_;o`UK8wv1Qz{hGmZWJOqq8zSA+^{QCkJJN7$Bg4tkMhf"
    "JFR<Nk)8Dh!0$~Zra0_!^*l=2VUOgMeG&QDGGLa~Vc<wA)u>2s)#9FK?gQD_Q^DcgS0ql@Tn;lnDp>vR0H7Tl-pq$8Rih8qZ;J`2"
    "7iGtck8$<$3rRcl+c~hfsh?6xgc=h_fJGzzp$IagWTYI4f)e+*t*-JH#V|t{x6u<V*zDG$&Wn<c2M@(CD)%x?IC=X6pAu1Cd`PI#"
    ")orx9VT*WBpKHWLa4{G#Ch?=57T-;2FuCH`(Gd$>b5-ZZQNkyDbN$Str@Hk1?#imbWSvmxOwfbuc^}Q>%oStT@B!K*6iZ?1{q#JP"
    "{4}$>h8;-=YSVxwV;&(_F&a<AoGoFZJutv17%ZL5-vk(!3ZM&XqhcIU$Tn0Gz1SP>MNw9>pDkyz27~G}E$<?&6Isdvf#BT4l5@z$"
    "iX1n;x+vW|A1>5w<mrH3)i&4`Zm?D!26pFGXXe&Icr{}F#RxB{zk7}45W!0GjWF=_3Zi9e(l#KTK>h~2eh8QoXpA8kU`5pc1$*2v"
    "5yW5_V|XfdQ6RVeekfOwJZILor2m)PL*9Cq-F)43<(P*ICahglE%L&7?`N0<M3mdgD@FR<b!5uv-X<(IbUUsk7aJ)d-c#Y_UgmxJ"
    "@Gql=bTlynM)yq(z9ImJpf`O3x`q6!j5}vvMg>zuR=XGo8}4hHE+|UzY9oiT5rF!*bydq&CL;@#`L&x1fHsYC{Yp5U!VVH<Gs+VS"
    "z`tdr+h-)5@NlrUGNY3XPM25?R7IL7x$qV_I9pZJRh)T2)k!<$snUJ~{&vAZ%)*N^W+&@_b_12i_~{)<m9VQ-H^%9?Hg4MBD<8q>"
    "0uLW(3=bx;Qc?(*A6dU-H2gP)xlQ`@SDB$=eeRqsNth)hHN2J6f@^AMhT&(Chno_Hbdcgn#NJP$+4wp{b%e@=P>|8818gFvX{-4N"
    "gcP;v;0{IFxO!Nmkag53VN)Mg=r<tUAZMgO@9!al6W40j^{}3U3vCz2jQlJ$^<s|?{KxTLTO(tTjaO_`=$~(DB0|%K1Wls*wmQXc"
    "!)!PTMjR|0;=%Gd?vA8&ss#iik>K}oeZps<s3IS-Dd3AT1^!+PAtprB<jPfcsZ&W(KF1eB{=>&m(*JeX2VY^Gw5(*aMYc7P+Hdah"
    "Fsm;*H9!}ud^&k{z{>(hs6*d*sVGbf_z@&7u_ZcZyuXw@8JK9^L~0B!`0h?(O_^^>8NJ>vOC}WJ-w@3&=2+{IZm2eY2Z0!tHvn%z"
    "ZWONF7uCzcjvc<cvho#~y6fS)HtXH>W}&c9aT(RJQ;uctIi%YEssqlSP^=!@-ft8ybc3K0`PnQ0f3Gv-&oLpdA2<YFYBfcp;EVlZ"
    "42(H_y=pu7h2zD7>8m?RqGN7J9{S*#%ENM0{3WFqDduL$ZQO-LIp~I;Px^e2N7UcjnT@ZITB*aZPjK91AEjPxMaw(OZwbOxMS<G("
    "!EI(zdWQwfU_-3l_fHTs#OyO9wI{ir?;PqR+3HK54_{+aTmG3jbeUbcDHOCOrAda{1*rTObSnJXEi8OqkF+=;^Gw|*O~y{}+j@j-"
    "Ofra{`A|QM>V4Zt#)!ZXAn0yP=yKcFj=S{{@w=y0^y@T+JFWa;@gic_r(0W|{LEZIeGR);xMX~Q1&R7rziAdB<`uMLN7xFiBbL;*"
    "VqGBA=P~|~5+mM9D?BmzRw+io4nckhu3e7M6>3-s4qwn{E5c_snMv-CkYY0F#a%`MtA<WRT8c7-i@fnXVenZ9O(m}i!H2FsKqdtJ"
    "lfXzs|H)~Tztb{ic+4*gRBJoIn`Qa%7{*{wSlj1J){7y41)%ZYVXU`sB2wU-{DkVR@Jk#4Jk@xYuAEHYXbWRw{5GhZk6oN}NQ5?g"
    "orF@EluW(=;+67H^`fGYwq^F(Q86eNvK5|d#V8LS&(&^K0PjCR<0F~m(kR2q=k@cbk*w^ajUFFIngPKJ+1XfR<{g-T@(NQJm2)DJ"
    "7KEF+W-03o=Ph~MDv#Wl&T!q(c?`ugp9f$u2Lv3MV$+gN8-adARWM|O8BGo2ptv8G-8)P83WyhF7yoc>V3qV<O4>R$fbQCY!>g}<"
    "f)5vP6P~rWAFuIoSM=&48qX6>ku48!HGi@!`J+3t{P$<Vn`(z;++X@HURu%mn44TTkB^$1OjXYSuEH1b+R3z1N{vn+iR=O1f#g&k"
    "60&?P$MMdco`LYu=i5Tda59QM=Lw7!Pbd)Wf2^y>!d<L-PPKL4C|EZ%JyV%*Pl}pQZHJTigoYL7SK_+K5pS{LEYeC0QvulnO29BU"
    "WN8~oNj*~HuVG?;KelNEP#c}C0nrzQd8DDKKwq@|;UjZ$LvF3}9r2KKAYKKyy3?}%@?WQ4MqYMGfCLA7GaGUog*XYsahclNiMfW`"
    "=CXa<#=L8Y3Ds~JpG-MHB#sn5#$G~y(&8dWJ~5cy3KjGVnKe4T$HdE#1}I39CYVo1Xtd7Ctq5o=sswNAX%1_FQ9)bkhl<9+5@6%x"
    "F(-)45=a&PAXBKqDXz<5Y)<;*L~<8d9jWCI$oj#OrsF)O4z%MD9()y3w!^|H`4?LS@DZX-%M<!=WS;{_>&;cccm`IMKAKl>ZU=bY"
    "|K;yNbk-H?Kd>I*UdhtByOxNhaK1gmmtRuQ-EHYXWdF_Q{YLHCsl!8{(I{KPR&(%bp(03Eks}{W7%A1Hx*}(?ocbyIE_0Orzy++`"
    "9{qoWn+J#nX>(3lY(8i`Y-K5QX*Pd9#ClQbWx?^6CRdQ4fR8YP{Z$Nyq~?2}1;(!J;l9@Y=*o>oG&K>?sR=3PUeu@n>JbX3M|vW0"
    "zdVk$=-vjs6+b{l??uFf*0rcQidq207tk?`WRkpmzg?wDhYM<x12urjwfJC|14Q7<X|jZgJ9MyKt{itVC+0jbDsvflzdjHj9GBQ9"
    "4649FhHb}{I0wmZn9u2LBwE?63D}@x0Je+`7x+oW4~at_e{ALk4eF~cTT-ETD8L*6wO`UG)8;gOLAbf8+e&Sg|B1To)roZ^zz3=H"
    "kh(1^!pAU&qSwNfxnjpsQ*K*|wsZ*I--A=K1KnuT2`O-D>cZYXQNGYV*j)cy1EoQ~dmE*OcUVTc@}>ghbyNn3BUvf~V1E<!Q8a6^"
    "%!HCu;IVBi*>k`$Fok$+Fd9Fd9QHx|OT9Ccsk!ye=7fu9%rB6kDr-JnOlR?(BENcU+8jT;w)_Fr6@L3<3TGBLm)GZsgp~zhk`Kv("
    "fukqaV+5M-+ow81$TJ6cWq)W!xNe%R|0TUgWwZd7KXF$nAhM{gF-CiFgO+HF^3kK7L%4sqjSIi`BP%F+)uba{g;{{KB@FnWOm-gv"
    "dr=^+mp~%t{oP+CV<c_?uOSku>@K0GcC=oy|K6tfvOD&JUbjbxuib6ih>ecL@iNm0K8c{cY6BnRi6brYCbyVpTc5_i@jPnn?!|zo"
    "j`ukw@0!a%&EZSr-*d~ZVHo56AJu!UymeabQ{D>86vb7tNxsLiBwbYyf$yaUV*3D0BL3&FtiN&}k`*c{-m0xe<uW)+p$Iz?<TR>g"
    "{T!TUTo=>h*!)VX04oY#n;N^L5mDh`wBp^9ZFG1e9ZiJOKElV0rc}RGg`embu!`h~zwGNJT9cm|1F6g<e69f2=!WYSf;(lDS|Oik"
    "u({US47=F+dr=EkeT45V1a%yP?X!(A4weU*YK0)FNFkyl$cvTwrfvMNdtGA$r|wGH>*Sxq+~^#*XVxvw9Bp~9Q8m#xjwV5>trPLv"
    "0=FXE8k&UFavq8*kO9`wef;yG;K2+afhsd#QO7RK?Apiy>~s}iTVG)<#iW9io$@PvTT6^LdW}LPZ0MgV+JPI^nkAt@%w%N;R^?&E"
    "*$?VxrS-(Xa!P(wRC_pK!vm8uR2k@+5XKZ6s5P^EbFWUl&fmrzH?y!OK#vCHWBWWu!2$M72~~w$c{L{uzW_6%{#t5w`JQ|i#UE1;"
    "PVnG-x&WAF@=dI>`t~QljwsG;;?cm(oY3lx<eadZ9x<7%hP#rR+nRZ%OMaFChO*&a6s8?dt$Aie6Rb4LW!)We&#vB&nnmzz@yBQv"
    "t2v)X=$(UUY0Na`-WRL=t}RU(5bNJy0r1`3ZedjwK*;fPb1m{&*Jv2?I8613W^;^Qvp^}E`IF`9{(u<up)b&L^fH4SNagc(tOV=h"
    "Z0^L5@1=*l+e~hxRYNR8g^UX*$H`JI-mod|C%#coENGtp@B9Edo{cP!6_b!5Sj?R~@WyD#$X9>0pRP!|kxQ&+^_K5+mj7_atQdK0"
    "t<{G*s`Xf~eiXzfXcbU0hsw5N-^Yg@X2@0QHv?oXKUx+GnY<aEzZ~4`QDbYm24lbRmzA%f^&;)=LsW^susWbExOH~WdrNLooGS%@"
    "HpVlDd*_I|&#A(t2-J+wmFe#llr#Xb;7mufoqgNo-L!<u!!)I9^x~X3M-T}5>3avEefEn=lV~FFY`=_v0_H*$xw&*-YG9Cho4TtG"
    "03lx(m@oS@iZM!8X0g6qmNYXNLb->rjS=O{e=Za(LfnZA3i3>4WhCT!fsPV=W5~26dN3(QdN`jNQw|S7!DoM7x;MsgHGqmipAMdO"
    "A!5QK=??O$TU$t(q~1*VF=|ts;;!5L=eM^9FLUgWpHI-sb%&50<bYb$-2|FkxT`(n<xqt3hF^#{uq(YcfnVhc0ZoP^<%!w{m!fop"
    "H>q>UJL_5fCspR%aCwEvuz$n+=h=D<GA2tRx|+kp$w>M98oRk78GCMQ7ySK4zk&tI5-QoUZ|kZ@<UqH?M2$}4TxJZzt>?AV$Tvxo"
    "<&ae4cn@#|VWn>ff7y*shN@HOV8rs+56Zpck^fZ*k+09AeU6y|t-jA%S=e}T_Yqg$D1lnBs@pRRuc6J4qg{)hm2n}9AiOSM2V&Lt"
    "W03EPDO<o5c};~IxEg7&HRpXRXLk1?zod+$jD!qXNU4Z40R%R*M&sVkxjuYs30Bf|{B&5Aj;iRhAu0g7Nckd>i#YSl;r1A+0x-Wb"
    "*nC;TH)og7ZR^F7ZcgRW33$)d@ok=L$IdZ~CiM|cSs}X21VRHl&;2RKBv6p-{ePknvn|6|aofab95*dA79zj}K#dc^7zvnkeVeGP"
    "t6j2uJ8kP5KWgWf?$=IaKGOJi<W3D6Oy9I2Z2pnI!4v2!e_ARF*K3AR6FFAi!e}EWV_rekdfK=mkgI+7$#7fWwjFv<Lc(ITDOt^d"
    "IqlF&(s$X`6N@`!vo4AZt&v3zG`_u;ix4rZgSOVV{~<FCo_D5;=)oAO3LRn+Fag}3iqmoAM%za!jz;wr;m2XL=Vy$dB}JS_;rgCn"
    "Q7B+72;7Zn7SeYny3b)a-9wC`H`S)pF0H6e%&kycj@2^cEol*0(zZU{IP#z)`G&nj7;}&3CdiT%b~tO(@^(YHnLhqkHFQxemiT$c"
    "xer;{mvK@;^HdnN2|rnT56{WOWn!ccA_7dUjb5gsq574RS2ar~&APM_bYW1VhGsmyV3rL1jTVFW!rHzZ8`cek56$4KJJoiyEhf-|"
    "u=IUO4kY_By8q}A1w~{)VCz7Q8FTxjiY2in4k9jEF^oA;0dKe4-$6=8el13fq_%(llTCj08~MvgXG;4Ts&z?CfSQeqw5TeLSqWS9"
    "Ny=BbJm++z7^-W-!QF+iZA2y^bO||n&45R6%MR(Cv$4jSlCW57{iVfRa0C9No{v|8#@S+P>xcJGO4V`saEg3NQ+S}uO=JHWRE^3I"
    "MZf~`pQDZU9|cEM;blbGMOv1KHCxC~qg9n4^ZM&EyH08^I_WV2FXRj}>3i^{zH2l|Z5PgGUCmXsEIjh-nkqOkbTLb!jwAV`(@?p1"
    "$yOXhixvVX<>OesrJK1{lIH_+^CfqU8ItGrnx;^Y84i|*IdE9==m2X^@<F}aqFqgLhdaL^w37_L^W^K^_0dFV%m+|JromlC2^c@1"
    "=ky-J4nE-pHSVO;>4*!Knfcl=cR8U<-&hlj^7&fsnM!q)!vsE}<Ta6q<XoSS>>n+~`!ZI2?qmv=PHX+m9ehcs(Z7OT4lwWaPKYNe"
    "w-+m1eWC;r=rVls>1GNB_5U5!Ej4B<In$q!(5d`BpN|>;*CUk9jcs;iL(~{1OEf<49gN`sGGX-+<%{**huS-=VYgXoB(W0v*Fx%U"
    "4Ei<zfiv%ux})mQ9UDd4kSAIwVh0yg*fYvD*IJd|?TNY2tCGg9409zM>Jt_{q=9DhqsoBGWZK1pCr(=HUc+kfC+EWE)Dtg*3WO9~"
    "ytqo(|9s*X2x~q;gpa~U0tGpj>??A*j~ZROuM$E$+eDy5R5aj@psI^{MLYUV)XyZOyZ+s#p-@Cr&$-X3CghmMt<yz@M;6&TFMSdv"
    "{cX<Tjf_lVoIzq4toP4FJc>Wi^cE9C%3}fs6$IgS_g>;NlOi4|nJUV{p`A1|M6vm@Q9&-1OfjBE3$zvp&sOYL6L@+o8pA{SgWY0S"
    "Le*0J5HtDl=wzoq8R{ARMN$WAVP?;gBGHgAOOk8@R@y?r78(5NPf%?FTkA+B4X3!DACOxFBy+M*znMRr9jI6eDxOl8hlEfEL9#i!"
    "RTOD|5$R%94MNdAxqG6?FC6OadpwprhaUkIrkUwnYXA<QcIEc+TB|{$K}G4htGoqXei(i<Zi_*Mt%en4z8JCFPMUsHl52;{Ijs+x"
    "<^Ul_Lx@ti(xai>251dV>PwA>9?9XzO#kVp{JvCF0V0LAGb>fcVuDUj3tH>TZ&iG3{74{wBBdj_+Zn{<GFIy>KCCplK!H)SxDh)6"
    "&6Ca4b6H&X%RId;C}>4GHU_xI7pcy)Xo-nj^+C!}jl6{3rtxmeb%B})F0%ynZ{26`B<=y<0|s=NFSq%vzSscynaQ;xU$v2iaHkHH"
    "k_~8hc2`Hs*YsZ6u+6cL#d`+YrWX`-0kl@y`o_svvE84vd;$6I9y#jOC<U|JaubljTl$gNFYY>)`W+WV&@C(*FVd{ws^?%`XO+M#"
    "OLM}I`qjXMxbG+Dm~D+w&qlChhSAxSY;T>!P*X6G5k>-PV*=S|NQbC$bo0sy7uCR}zxx%WmkL@vx=a8X+0>-nSgFCw(|5oR?mOYM"
    "qqc#Lh<c4MMcU$E8lO3;pfCT4Z5<fe=nZcxC|}~1;&)Y+x`Gb&{Qy;-u~x4fF0Wed;r|Y!+Stn(n(}L<jm#N)9_e&``u#~RpbRIQ"
    "ibFB_q3i$cFG%PxPg3I<yC7e@UbQck%_s9JGmVzaT$<z=eIEBsUsm2a!m}s^K0VPyv4m%cWF0Y8z*cyShxHUn7$+@dow&&ND}8eX"
    "C|sXtoXra*!OayD(;K5te5MfNX4{qPQ^{nXlXu-Aq)+0&H*VlESV#r&<;;X+MmkExU|JVH=@Jp@!Yc^qtr7C`<X!N^&7*5ZG#IiA"
    ";*R>mAU_|`ayyK)M9a9#Z9RHKd9X$2YJ^bGAJmk#`Y4GVuJWsC_(4sA?)g<146LN|ywyf;8eRAIIAz!^oL0Mn;d+QLB6fOpsgsAr"
    "MhsADe-Urru$@|A(g{3n;|6%5y$%#mMd_1^iOfH=nEnfmndsqUI%I%fB(EyVU#yg>djnTcht*N}(z!JOpyWDYTlTF?bVG2!;%QRi"
    "^5pIO6}@5s-{-Dt7_K&^4Q1*n;KoFtS_yHTxczI3h5hX4hGQo6Dc*!OpxY=O+u~t(u$3~SqCy{?*ER&b`M`SiJ74{9Sp>16hPhy;"
    "-uPet#ln*jbN%TD=(89tA326IB%9FgI5bOR1wf12sV6r<ds%Zsg<yEb20fv1D*(&%><p3i&bNXY60qmQILYmH+0ANvkP29YA<po%"
    "lXOlmuW3lIjFHo|x3D(RPaFlQu-v@+nu!N=T#qD>$Y6T@<Z?D|ToY-09<5DI1E_wH20yg_IoOy(eW_@r4WA?0#X~E$A~Jx_%8U8@"
    "{OI7Gl-X7K)L&1oA8clI1~6DT1Qq8PiKp^B5B}?Q4BogS-<=o&&nQNE_chw6q$08Y8Af=18UBH12pcK?W&Fvc{Gf5Tp&nA%^HiIO"
    "-PDzaOZmYA!@~1d2;Y<{0ES%I6_+SjYVN}o64JMmcX*_DEFcF)jGdRXd_%YQ+Z%g)J6;7zzl4pj9Y|Ris91$}fqnp!;S$vogp!@Z"
    ">S4Ly<?iS?;^BEa0dSmWkp1Wa1N0S@OVvAx@#2d5ci&rshG{$ry?q2h;_}Mkzy0%)ZW0&QfS00xOy%ANBs&UP`|c4uJu*?~RoN_!"
    "b<AYLA(a`V2Z5w~anJ?>gFh$-dOE_`gogwH!kp{rO>PYCG2OZTG6PqBaz*E`cnS$g&|V{tMUXQJ^UG<TPU@&*bCMSvuvKDb0Iddg"
    "Rjj-Nrk(L}!p#pLwhE!Dc4zkbux6*)OPIJop7<Rnb#3i$d5=1F(wBDixu9FKgEiaI_U&L1w6w43?egbCbC{a6sjog!XMlm<Bl#oT"
    "WE`Uu!StcT715reoJ4DP6~C`U<b9$4=}hcWcGuJ4^GJsy4le`J=$er|Lb8^y@;KZ?y}2aOKr4jeqfu!xd9P&DH1fZ#N!CqzV?`pB"
    "mq`IxJ#||$b`@X>X%g;#LJMtnRaW1y`U+7aFs2x=VWR*+Ex<I=rK-18omcxCD&YwjZJM>@K?C{m2MS=uHPZ^**d3Qwk52fgrxcS0"
    "CbAUKR^zXGaUcf$r@?DA^tvUf{$mR~M67JxUutdBfVls3^w?Yi*GAX)L=~syyWdBd2Ncdigd_QyfydU`H9L8oHm{EuwA}rX{+-I%"
    "S44I3uXL1}Ica@Yth}IDzC5uz^sCc^$NqHALqIgB+uHjNFnS?9f$<G5K2a31!vZ&mG};E#0swD{2;z<t>QfmpliCc4OOH6L;;7B4"
    "_LtN7>JG<NVSQPMcIRP?SoPH5pNytJw%++`l)ga09r@GG!bHopAX>6NDngNyt=1_9?{UjieV&gX>XI@q0JF<ljgMV<ik>Tsw)&j$"
    ">jUN7z!hb+`lCV^1NGHyDdR4J`};KzU4+#TA+c0-rNE`uYfbS<*4YY-vUZ{A(ZL1-lELbNwhjbr16VSFBxxK7GVs0yk9i|j2>C{_"
    "vbt$JL9ILD^*;W{+LKBwDi#Le3m4D_@n19I-307cjYZ?IJu@=nC~C2<eIhw~dKROg)sem2xZqOr16aZ>%s5#Pl9TsQ^DNQ<?k9UN"
    "rR#Bohzl1hSU1OO;wd4-?2JfH#_7N%W#kC1j8=^&iM11nU%G+!%gQW{CXEerunJHiXm6tuHG^I6#cM!af$M_F@rGA`#AvmP&3Mb="
    "cUf~<Q7$8(d!iCg<aG&1?qoGw<#Sb7;<83x;5A|GHgz36!O(fIDJj0sX6jzujEOb3dD}_NB|=C|6!^i`)^9_y!w}Bm4dKBMs7rMt"
    "NtmnHPoUW%v!(Vyz6^L2YVdFUnzYGWI9yA@5QVJqFmEe48~UD}&$5=~YpGOQSvg~5X5xS2^e-%i;l@<?Ls}Bqo0#9L5k?lSuvWwR"
    "fiCpW@wX+|GDDtAnb{cjA~Zb=mRCyNwwhdKO!@3K3z)JuR8-!q$mYlT@G#+;8SGX9wJ2C2_@xSC&`Pr$vN4eG6gm5y8~USA;U(EU"
    "{eV<^dP=E^Z{NOAl59hnD%@{q{*vUhvrAhT5I=z%_fdWJSv|$(E~tK?w%4d5%Xv%^Dmm71YUDy>Oy+#eS1^@z(tb}1R)zk=LI_AZ"
    "K}>bw&_uG+g$QBo?dp4AWa3W|x8^+nrTwTV3D3$Y3BhnFiPyY3?6*f8LldxS&sP(2(iF+q4iG47lS9F-6kc2s>8=9yr;GM?6pxFP"
    "?phVrj40^gJUlNA%T&K!KdriXDcMzxh?qjw?pX|`H2^Lpe1QJw2n4c9cm0i$VkMB7k4ALnyA}^eth9P&mvxsvOg0O&Z@v*Wrf0)L"
    "n8%LJ1i#X&dNGB4*7zS4n0K7NHRp{D?t33CLC+!kWi)Fe29C9$5?d$!c1>NBvEfYz6L6g$Mrtql7y~8nJo;KFSg+KBa|Ki|M9_4z"
    "i1OX_zb@R{o3Xz-XY$NMH<P&$&x*eD#RA+BT)KkSxLo{W<^YLUnAzeRDmf%Y8{!oQ&6N_htTF)#u=uepoX(G7C*ERBZNZBQk&QBX"
    "kBzV|y~@I<AK}E_w0R!%D#=$pEoq6k__t7vs8PUUgaljXdY0<b`c*|K_(w<FC@w=!Wn9ge%qyR%=JuY~L8>dn0FmkvfDVI*2NshS"
    "r?-gP@Bv|WYERUzO~B!z-|Q}&Bl+|m>NM-pu_@hYRdD2m=-|TKdZ+9VSE&YycL{(avQJ1#{uLP0l2j~YAz2oY6~Zjda26AeRf27S"
    "rB)maV6COTM2Vrp)^0q{Nb<W~kr4@^Y_pi`)!8EAkc(X=0*QOXQv~EU$5|woE*_!Dx5R)V*hLDJ!-ge9a#=A)7&;xulpK6-c66r~"
    "!bMpwH*^dmaOLT4Slh4K?(!-wpw1W!>*;i_Re~ud^fD0*LG@u3uXOPXUxjy`G|=MCW(R6UF*EL+`N<)0Ldt%ct0VX{=FK-g(O0p_"
    "2Ar5&^pKNpI|ua?<$=b86`dRE?#skXs1R?FR(m-QEeRiINI?%|h97}tfuOJGqn945?ddq$cnc_2UlR-1STr6+^jGk&6%&~A;wusj"
    "S5oLvfZ`RgWP|iX)~it~Pg2Jk5$)@s+s74!d3Fug*5JkEb;OI)5R6h^6WXJx?{X;=e~&u3e^62Hb(N5^6h+JrH30TQU8y`84(HL)"
    "-^d>hF$g$Dj6@m`^@MWINA!9uLw~C8O8`V+UmMb#R(>CAi+~=lIe;_~0C2lce#;|YYtn?L2%W*7+sARzy)=kjNfao@9J^`&FHeV2"
    "%%ich?7IcLnM0`Y8Pt)^K3FN2$%*EhlT$bAACB^O_hd}s=vS6PHq8`(J7(Lo@uB<kY|RdgWSmA;o8umO??%OSn0Qe)_e2U@UYeg~"
    "7y$jFHr|;{JJ&5H)k9n2o%G4Lb5TP?$p@N_-2SvR1099V^gtr&#%M&@LU96fb~>oUYxM1m<?$DiE^>#Cat4yNg!dQ?&?8|UeVzb8"
    "s*%3;#!@Yh3IOc$uy(3ErWcu59ralLx5EAyh8YXDwo!DIkgh$x$0=8DPiv|e;{6Rzg89ef7;tUyb8HdPGGkw9`AxIzEXFZ@Z0Ni5"
    "rL}$RJv<|4+)~v0S8LLqT$(<WAtCNb(cxJN0gRN7B|$0{M)J^sj`#C>cUoz|0-KQR9B2P`LC?p^VX1KwM^QP}7AN@j!bzjiT7zio"
    "eKSVAqaxZ5AV7=u$UyJSY)j3>#^~wG+*9h&JgP-wh379#k|PVbp8a|0MUXyNES^cII)K0#wW?1$NPM;^jZl2}LnsZxMJauQS7#e@"
    "{COyyuza_3%);uBk8;pZ;_0q-mru>=|Mq<LFCG9r&#65#EnA*PdV!g+p*sG5v8k5AJ%p~cXkgHjJPI5rW~V+?lV1+>x5`rvX|Y<5"
    "uHa=v`MtdMkXDw&v_GN(R*7}kq5FLU?Es<Y4v#!35{PQ1b#oIsw;%=OKdq5r_7(O?pqjBgco2#mo_xN#p>`T+M%fvp>pPF-k%eFn"
    "v;Lq{0+_K<v^%HnBK-P<2~f#F9#U?^Kp^IwUG$+{YC4NLzHl0M76zINOa1fZApTn!R4l=)>18spOu8nCm4P!Vd$_22VZJ(_W+xPY"
    "GSsq3s#tT`oR66W$?)+_O(NA_$@9mEFHnRv3a;Z12(z+93RIJb^D_YgW~=>appTmq=1xuT7+X>yedNp6Yo8590u$S&snSApHjrGu"
    "2ScRgFgw!lLEKF@!VujcSN3SI<QZ-_bhuR0ez}CdvVHfiz{62n0u6u_(fBZ>1&ayg-PY7mNsA7;o-UHoJg``?W!E=jLQPhDJ8S~("
    "H)Q&j8d`X??~XhSX;gJ&kOZ2JE*?@lfBv#d`4}>duC`(A4&VlBo=@5NL?MPC!L|Oy*=SHX_MS@kwb|=3-}%V-sRln5mkh2zd=KB<"
    "FW4_PR+MOySeDUdak;VqzjYl+d}Tx04%QuI-%-pgK0b~akrV(jSqFJauWz(&TP0w5BPO^$(+Nn_`g=4pXfFEP*cb_Gd()D=2i^qe"
    "5U^l<D@jR4+5w^jIL-H)KILnaXIG-~1qpZxV{iqw@WNn%Q&AOy=t(?xUH6q?SIlnx!TIJ*P)JTfvuR2<4ieM+-`$97q!CuipvBVK"
    "*a$_HfQ<b}Jkzk_(!jkef4BclqfsKNJ#qp_Rn2$6hMptRn-^)6$tJ)p`Y)vOd_h}f(CB3jk)+Ee3byvoZ;8mSWCw^G@U(K)k?Hab"
    "!7m%s0^({w@^J2<@KSEew=9RYXRtyr4OMC<>Mq*>Flm1&GhQpk`KqtXD^cJgJl8y>FE1Q&0d}GEGj_x?;)8?37&;&$vTTA5>DCJ+"
    "?D)Q1avpRX4^ZmE{PfT#f?aNk%Mce7_@{LM1`WnYu0chFBy9)sH+5R<M$LT@7l5jX;9O7RJI&h<bK>~2vOpD&+3Ujz*&!ihZPzBA"
    "59CwZT7uuvG1Nni<Uo;^^cpX1-?5YY@m+7L%s8OUR2ir3%o_x=%LH;L!E=JDQZbJJZ*YK0otyrw^E`GNc()n<g)UlS1SP2)!7`m1"
    ">!^YTNKs**92SFVdHNFBat%f8QH5`*k{|#<B{v<ov8VD$l#60s&Jh+<LM8$4{F*)Si<ufZ(DuK?*7;FY%@JuZ0^S-w%Q`1*USbLL"
    "b)cHRuO0qyiQ+r{H`^+)cBuRvyKI(JNL3B6l4ukEspM?4kyR<B8iN8JQ7R@9LbG*YTyJx|d=Ea|O+!dR;;Yu0r&rBO0J7f+ZlnZO"
    "V0v(T!#=}F#0l0gHwy^`DMcnG%SUZ0Z!d#WvaZZ6JM6k(YP)eM<#Oh%0P86)&15l--*ii>H_(!Y#)byCGgO}Cl-ooH{jx6d3FvX?"
    "Xua(|y<vJ<Crx1XQLfnO#0|*a^*Fg&ol7`_B0t?lE%_5uYrH9`+e}f@dlcZ7vROdm#*wCWshtcZJ(rnjNFWgM)Mbq8j605AUwt(E"
    "^F}|ne3D4%tadCLFe$Fb4CoRDP7zc%V|z!IO>NX(8shG0OTw_DEDLZO*>fu{p7w=~rUQzqX=XxOj~uM#ojEWQgV1}VLsvDmt`Kwl"
    "hB4?_*C1KXOu^+vfl%2ZuZ&*g0>Hj5)6c;JDpIM7xzG+#GritNxp8GuavQH147U-S?SCv0ErRb^=RKP)fv;>k42l~n?m(yVNsk<1"
    "^63@<gjIal{=$B=)Jn)O2?Y~Axj7@zs<9;cB0Du1pZwZo<u}%qbuWj}3w^g>4t^5W;j>(%<}%ukHv2diN2?TD-9V31E}~BL^^n%t"
    "MK6USV|HV(wNoyxu3A}f%2Qoy*=_l^UrDU8Ab~&gSpewoK2tNuDK)2AU9J+$rQMRDmk#3uK?UVRBkZ%f3G$jY2unAXLEQc6=M<0Z"
    "OrT&vELb!T6HFno3>oyG3#`5~WWH%?pys<BM8xbQbHqC9`KmnfX(Y<3Dc#rC_gP$Ylr_TR(g^DPf??g(<CNF+q^4kIn{^P*NE`e3"
    "8q<36D(tN9NJChW&!Ps2SrD7Ke>8E5XX_BLoTLL9gMI6i#NUZ4cDc~u5d3Ax?0ig}CrHo2HY!KlJnK<VmX$dunMA%+<HHZK_A$yX"
    "yj*tlZB32mi9f{8znT__8+y`Qq+L<f>k0rUqCEsP$zD2CL*w$ixk{vjItB^3=@MX3m6j(UcwHHvh}1V^I0W%VLDS-Sf!tzx>QFWT"
    "IOWNBEuTvx9bt%FkuRL@(&Q|%yCh=%pQz0kgCXKPH}Fy7c~RHO3q58jpnOzjG4j<2437<U3`caZY9p_oLG?Zz(sFs3I_!He>=l34"
    "BnZtsUz}fl5}jSun%V<yL)tRFazewbLiQ%gxD_Z?R|Awlu4!$DW!LTBqW{G`P|t=@d4AnFwrIP-zJGp3;3jS#gK%%e6vA-G&1RV3"
    "SyXDvvnioYl4{<zPODO*&ISs6n-dnxQZykeb@n?NH-d?LT3StRxEil#Ci<P)#)$D#?pv<;UpS71Rj0cQYTTlL6r}sj<j;NdH3hih"
    "NxBJCc;;K<675Lp{5CWTFi4*`e0LWD3O^h&hG^ayT#3x$ZMtP-0svX)l#hbZ<2N@VI8{Xeh3#LXkge^EXi>k}15V1sEl!%kFJ~hR"
    ")~B==B`zNWdo1B5$SG%9mtUZmj%KQ(PbJsVnr$m`P+Nd_++?Qz2>zD|oqQ8qVcmPfgxxKJ?)hFxG_-S;Zg<;Rq=xKk0v47)934Sd"
    "`+d+OEAM;>KtohT4>YSl#8g<&KA5krmX-@ITgA>?ezcopm#~b2zvgqU5S_N(YrJoHF8!@pkMFv|`0T|XV~i@-wB*R(jfyRPPU%su"
    "Xb)M3&Xw)>?Kgtagj_n-&Z#g&OZr86_&b3<`n7pPXKKH1VLh%_Fm&8@5t%xVHUA-4!j8@6Kf54AaxYPGhv-o-FD@e}H~LJozOD^N"
    "v8BVUMtx6_XUVq{Dc?r#x=-g?K5TeMFRczdCBqSJWSSZ|WTimur@W{eXZ76MI!>7Arn%Pa-*kRc!yjSSi6>rVZgrZsd2-_(Q+@n}"
    "oCnNQJdO1&f3<lZI~PYfWkIHaseqAN*vqOMWMH3o>A;u3Iq~}IGARr+K-s!2WyiyiQmwcwAeNLYe`3JzRY{xv1_xADF{nTuZqIwN"
    "#!n-$8V-~kT49Nc%3o2WicYnw)xaJRLHG#O+CjNFCVz)8O?Dw7>vrNOa7%gvtNqE3hNZ4+_h0Ad4qrbA<A4APegf`p`w*s+;Tkcn"
    "s?@U-YEgdk<UnT9p6rH7l|aa5U!N3Z$5<VA0RkeR2CV?ZfW{|v$1q@TeZI113AOTRmkkx_gc%{|26%i~$&I;$zaFX6u@(RUNI{^V"
    ")rrVqQgG-1&nr`_H@}r}2kDHRS=pGG^Y-`TBzt-qc1~|0<fD1a6=QL_$$4*#harW2HrJqg8+TPcPa2?s*9{M61MWOSrH;5oiyTrD"
    "{yc&&NJPqf3`PyfNFm&*mlx>Fe)BQ~1Ce%9m%9j#`B|^Yrh^SIlZuk1deF-;ar2I|ZG1;HaLmn!=N{P-Ae!Cz!Y3(~U&TSFNVU=|"
    "py12-1X8b>%cqw?<3WM9zL`2Cows0?sFj}0CJzQA_JIz)x3yf9mDLJPC>R;2%Xcy(mp@z-`(Q3CpJ&u%-hb*jQEKu$5gSVYUXNc0"
    "36PjtnZgl3qXt-zF>*7W-|<II&@_}9Kt^=Q;`*3UJ@xHJ@>&>KFgAD~7(YNyZQBrAZ6>{8G*6?BOC2I#$0HLu-R8w4N{Ma;ke%*1"
    "e^t#!fX9PfZ91sNEhQ?aZDWoA4E$=c0-asI62lq{7JY}_ofJS!Y=H9s-R9RC>K=tcviCxP9$j(*#_(nZJyAL<md`~<T&A9z4$J3O"
    "cmSSLzAZcwy>qEpIfoN9XX)=ZzpA!f&-^pUoFQIvjLn~$Y=M}P`LL7RWtO$tF`O7XZGP9ul2^j(mZgFFAHiwfd~h0ct4x76PO4S0"
    "DA47#gETM6kHXnk_Punog__OEIoipw_&)|%{|hoTrY99C+?ii4n5(c&6HZwaJI3|+lf`PgjQI<-(h+<X4M;*40#yOKEgu`SLuLla"
    "#JE*!7eWfbp82GLWi&+xAM1<U`WdE@Lm8gq9MDAR6OY=#1y=Ecfce`2W{<8YC3*N38^&D}1qwF&A3IbCnPX|{&G`SF5DbX#sMH5r"
    "s_riWu6vub9Zd&szVxdY-=E9|UA?u_2WmblxVY)ad&eQ{30TRh6b#|$4U=R0qc_lTt)^YrQ~GG|CwWtETX%-+^1jC7;<D#hgtq33"
    "NaqDpA3J)9b4^)l+#Xv|Tsy;jQ<Ezo38(e#B=i{~A+k{lz%M*6x{jwcWieECT2J)DCuMTOeIpr<D`%+Y8I)$d7r2Vm^i5A8u2xGN"
    "t!SHzg=*&ZTo0ku7&E?214ts(K%*ZsjqQKFW=kFX%&<Fq30t|$(qJ87k~SM6Oy)$}ufn}gvAH{<>$ejg@1k1Y6uvZsi}Kg!=W>~d"
    "k>T8b1t!i1MyFf0nq`_t8~(+CjWi28aj;_o1arqFHaRSPwJ)vd-tzX8$i9%s?@)FhZHSd?4AU5G&c@oERO)i|GC%!K_(gZsWb|pA"
    "rejlWU_3J?4r}XV#FZ1Z%z{E~6MFE6Cp<uj>>T*1)Qfk=pOEKaMiu$?d##6XHOEY<z+~)3YUiRc`%pA2S+xMcuxVeczcvXtmkQ|2"
    "GV#wpW6EL5Lt%m%(k^T{o)mQ?B}Y}zjM}eRBP^f-4y%aeH?FYJCbhog@cq6%oh{v*F068{Z|hC$=;F75<)*uA+Uh$M<8(3wr6H)Z"
    "n)GPLr3P!Or(c*Amit>*i;vp-r<}WKoeIMhBMp~46Fw65!p9_kRPKkNJ8$}|QHyon{DQKZY>xCU&(Qa1!pQIt7`IUzzyY45EzAo0"
    "JlBzjJyW0>E}K+=%a_f;f+swO5V$IgJeF%&RaFk+Wn{+ev<z%?O0JqRN#3ZODDxEwAOQomzk{az)WM7(i_?+(*Fd(%zB+Cpi@Yy$"
    "^=Qg=lwEDzN_lBY$ij72i#h3e4!aQ9v>GTdD5fX~->2j#M0S{5bd>t#t#p{7U1DmF%Vcz!2&=;2aDJr1RtnL*Uzj{`X=J!%hg6q7"
    "A+MY||5zGDB3+x4<X!5t=O@oJOoB7(k24eazhjRECPWw(|1`guz1u%xVmbkzxILBhuqbq$XX7bO?V_A?@r%bKM(+qp8_M$e1wR;V"
    "#m7s^hX#_`fdr0Kz*&G*()9wCAmbvMUig1SMCDomlh?eSY#>ELrc}&*&=$4(?G0z-ZSMDJ&{J+B0FFnn{_}F>eUis#=I1b*NcGj("
    "(dn|_6@=_n(()jZ4EuO2xF2QRTebgZ1}NXDfpcw2UGoKlvivM;lGsJr3R-g4kso6heW!bj4kMBV%<m*Cl{cqhg2g-tA9ub1PD2jz"
    "0TW;gsI1e_;Q7lyQc_o4+%d!c_>Dx?F(;TR6g#X^sg@NfsCcjy!aB90XYh*t?r$v&N-`A^iBV}aO$e6KUzl&?v38)xMw9Y_Bw9}k"
    "xtZrmP-l{EEjY<s!-3s3cNbTz<>FkbIO(Q__%wl4-*`${&7#P!?WV#Iu|pEvwmNSF&riauzvE~6k05S0vJ$>h)=)pr2~oa@o%)*8"
    "5m`GlJClmE`V%_cStbD@cMW2lFnJJSo6pTLdUCpPU=zYap+mLt^Vf4_$7tYp#W1}a%?$bD-7s|}Rg>GOcMDwiNSmMz<C6x?4-_0s"
    "fm^Qqd&3fMvNuE!u!2SA#-Im&Xm0rDX|O1Zr%%>>cy*C|;|`>s#SI*W2m=e2B4GgdZPtSkHIU~-3RQ#nFO{1>&s_DVIKRgRCpU#S"
    "4oVq!FGgQ}kjbWvTx31d`(|!tUq-8rHRezB<_{!m93C@I{9hJ3=pug*lul{LIXz|?z1Q=qIdQF0^lQyHipRGc+2aQ6o~sDIwjMWI"
    "$`u=1Kv#R1|EwF2VMQ_48<b$c5OOxS$bq2hEZ7AETNTT~%))p+9bBT#S&pxZ4%Nr`W1ZCLPm8N|{=#_Md%ijG!10zu${`Eb7WJZ$"
    "$Vqp?$hPWSj(Pg<ppM2K42uIZ^)6CKCUE?^^@7Q!AVu;E<}~&lM{aD&18Xv?*+C`eK>8WcOt3XFJQg>d^ohPPU;(2TWDVMH0OI?!"
    "pFieb|5BI8xD^?AC$UwJR^#A#Ik<+i5;lkg#?^`QCfEri{~wP3vI>N0fr}}R%acCPAQ}p=_nWVu?lxp3)=w{G#<68nl1k`f)K!my"
    "gW*_g*zCv2z0k5KGQ&wJLiWUv0Br5H6-!xgw@`<A!bLoJ`xtKB-vOeu`rZrfIGqnqFi^=b^?<ov#h5{C6zE#pnEGRwNax*Pop|#)"
    "7WA>3R+$>A%5MJM!9OiywpJ>l+8SWZ4T78b6>X#x!)L4*aR^Kd1${)`I46#Y{Gl?RaNbPMpf?t#BD#QlT4Gw5-ML%W5+mP~`)xJb"
    "MqZ1t*S$^LuT6lba`v2-6Id(ffOxp9bPvVV+=bD6oFjH2S|U>;a{5F$EuEF7KK3$w4kfkUe~gR`RZ~)sG&^Ts%@BoIXvE$%0#PC!"
    "0}bNqjS^#q#;DsBPeOE3fnB9}ff>a#nnLooa>TqtH(zn-(ODn0(?b#^UUNYV%u?96#^)X%=z7g^EBq~iHMb-h{jC=pSOZi=)v-8|"
    "ke_KHZfO(gkbQm>(n4`l_Cn}r59=!L#i$l{7?FO)Fz1c~MuzUA!P$P%39>(>guX!GFCo@g92d&G>>d6k$<Z7B>XL(^Cn@y2F+(Zk"
    "Y+y+0x<^v5&F`m8mXR)QO+H-UQ(*$AI=wyBqOks*g83<3x)5w~T=ke)Txbe0|LudO`M0;>+4tK%*M?``$8%${l~n@-Nb3Ts*}jzX"
    "B=9BMrEMZI%HTa26Wf$v9t;$z7N7L`dVOV+#XEo{Wc+d14yV(+8DL!dZtg7#e&}$9A<I|)%O|FH0V$gN_gIblF#b7&JEl>eaAYOc"
    "@`i}`>eV2k6|O*O1~0gh^t;zDw>Q=qebS4dqjIJl5UbZ@Y`z^kuo@odD4zg3L{b&{EvN6C&fkThZl0j)W5p05a$QB-HCL{7h!g0O"
    "TXEk^xlU#qOYO-i!~cHkJ;kVpcmTDLHl#%td>C8(c*=d%OPu&-C3WAb`lj<U&3sZc5{}lOPwG&a1}n)rUCEs~<7^4OvUhsd?U93h"
    "@1Y88a%JBY0TL&qQD|%+lkmyp(Pq}$fA9><MA|&FXUGC%Ay`LO`SOIad1M_bi4X>gt&lXq2-AcbOt!wPTd@_1^4L7h3z}pM2fKKY"
    "fr<oi5HjN~Nb6X8j_4MM$(#;XzAN;Jd#?*G;zQ*%r75mQ1X(!8Z0-(7G2eN(z1jUA7PIe%SO8a4%&kxUvXa*U+nc&da_PHAe2D5b"
    "#%R4O;YH1-5RmG4?Z;Q4d$YzO-sZfsz{`BT(j}|6qFnL1dT#)YH$t=hIy2YNU><jRi=hQ1%Pj=xh13*pdryaCW{yY~ha*k(#bzbF"
    "hHW7GMNUJ<Ko3sgRV<`|lD%9i^E|b7|H6bkAB09rm9p$(S+KTyTHf$dhRxG>`d^lwJn^()vQe9Ao1p;P6~3@cI#D%Fd%DU4TwJPy"
    "F!>smAts@Hf~F~1>b|8=P1l}Xxx9DVjJ$_ii0~h$StSQ0z9Ar+tJ~51mYRN)IjsF4a?)A&!8wH_puh9zHSD%ZM=<w-n3l$Z%Ey*D"
    "Yu<LvcRZSsUax)$HWdm8kjm3AwZJr`l+Y1=zKAZHe8X3A5}v`tN$u+Fj&_KXzXzbU3fjql7)-S=cD_qK*nN^=UF*{Yi8RIj99|fn"
    "eHT~fb!?_(y>V>9+&f81+H$?y5Ws|vZ+rzr-F1MSNL>5N6LwXQ$gVPIY#{`g(dO$##If&uE;7g42N)Lv^iodioBN!et(rsFf;U*<"
    ";34c|=CdFU2}^L+(Ph2+Ct@E(H(L+pa}(763o6h`n850wFY+-gq@D!ZgKY;~%h8iYg|c06otui2BsCA`f{0EV?bVgOVS{09*|ygS"
    "zdj{MzD%_Hk$5{n38KFNKWE?Q#@fzwpCEQsy*6upC+Ze;DXQY;M8oWD{$Ap?5Os@XQ^biy0+A23LN`<$bt(SpBq#19v!UScX>(ed"
    "%YI<u;2mohxhvL^oqSZs#*?)gtv|-(JK6p@DjUzU1G)-?ddgj&*6idZOb;*SfYoYCWI>qgSy?wZPb(NTul#kjFO{OPCC`Csftf>$"
    "98v0@%$}gjEOF*r8`-GHl(?M9>y=FK9Fvq#;&<6d;k^K6!h*y9#wJR((jE>=xPq^C|Azp+bWXWxl%te%&Q)CD-J6eC{f;((4e4Db"
    "N^*T`uoCG={SJPnZpK;SNA=zc8%~u9jLKmz5r~|Ral<<)=G1L$|85F>qSXHm@#@1-l{vNpo1E#IqqUM<JChBaxJ(rRFF?+AYSO`3"
    "Ys;<G)yQCKHhwMpxsnOEsQERi;0h+qL#E<t{FhpSlQ#5qI^2H2*IYtK2)=0)Ueb4MKX~I&<_{^1dQt+J+@Oh=lH@E{-u#W_oilzE"
    "{l%gd7IJ{e<ZCPdPpg|%s(`K_#7ikm)Mre-rP)yEC28@arpqEAakF+gOK<meB1<XqgfeXkKU!lfFJJx3Mg2E$+LYN+oUQjbE38=T"
    "+V(C=4tIna`ql^s0Vh--yxfop<osc6Ip#-|tyIH2mKr!^pMhwHY_9t2M-a#4U6mld3;On3CGIc>p<Lf9PqVeK-(YaPsGpm42S$p~"
    "KXEoW-|cU-tW1~Z4F0it>3~5Mc^Z@&g9_|uc+?E1ciE3adPUK-)*$3Bg@Sgb2Fn#KlRFf_>Vofri4`+D41%F}gUpk%Mj|tf0k19E"
    "TuV~i1Xki7$w?ThB)^Fbi%%=$lys^s#o4NLjhtg*b8qhw-!Atxo>xEMo((h>Pa-TwQ7IN~E|KDyG^8=+%K+dOh8%h8hC0Y2oI@^G"
    "Tc_UA8+MXAvJxur;vV}r4JxeuLJ$&wGs#04%oB}bdptU=qd$B5er|Q~+`_3{1P4!Lbr26~`_p5>g*#7x_5otZLpM*^!u)xNBoMjZ"
    "t7f1&m#xU=*oz*fjVQS=(G75=Ie02bH3o@fqqu{x<&HhtW-!QB!rp(*C516xg;~%c<%o^q+^T?a)b%s%>@7U5JK)I<RxNkWLeNRA"
    ">neR*_Y0;*Fph_4BC*tR0D2(#gX@38gC*0E;Rd?<nCew5U>#9ymaLI;2mi$x{sDuNu(#oW_<n1ql!A|>-K_!Ki}K+RC9V3gtEb;Q"
    "D-jCNk|jtmBy&e4GsB!?ReY~@MTrxZFas+k^AiyUojE~t!5w;D*iVmWuJVn9H>-Rj91cq@K^!@#gKKY#OoBo#A*lqEsEhBNzaLM}"
    "`cq-(Rr~jqO8k!I*b~^yL_|}%ayixs)VtzappRMl&kkr`mxM)Bf%2yQifpV2+gN^smkM|~1ri)l8+{Sy=A~iM@b#sUErwe`-g?ZK"
    "R&Bc6ApI7lt=iIwui-NE!V;paw!|n)>MJ$c@ybKa&8;>GeQ046imsThGRa}$9vsXjGhkE{cZ8r%i|F9lkK9RM4#=*@=@_09czra~"
    "&Qp=qx+WGaL=w+gN$hPh;0dbI3XahgD;y1oH}6i?278`t1|BS!#Y<5`Dsshb35GNS>!)Waf&|)9{o%#Z#(Id(SEz3sV!`%QknnnP"
    "3nk~IEXY()hc&5D()&R*z7MqI7#X3{4g1A#a*WeQ9B4B0If|#OVS;wFY#uMdUj#nwUkTyXtwn?e!krmy1I0;JmL=mb5fzxyRru=k"
    "1(PX<f4MeJC()l)q(WQcCC_Qz6T`@R5_jl+dpPh&=|7PQdA&??i7mH(^&2K_4_G9=Ks~{*k*_(ieW@jn-(C#_Ab+G1XZ?-1D6<s`"
    "q=sfVu8Unzljyl~0_LGc6gpMuS~2ge5jJln2-mbb>63<J_KueX%p@)y(<7mj4;V?1iQ6nmMON}XquqVJl4Vnf^7^$t`5l?0Tot)Q"
    "_6C%-6i&?Y|5ZA<gA={r-<?gUhI4K4e(`D;g)HC+zm+DrN9u;+jL=RMmJ~qVWMxa-oPM>%q(PCYCb48{xtZ0~2hmW}UVUOnf}A{>"
    "K+o()j?#@L-;{5+M~HcE&7@A68J<5GNmxkLg3s@n@2gDF1nGo_8E$Bck)^dgQSU-78jKqjyBKxKBI_-v@`V1(qfrW(f6x0n(|gLS"
    "h56bMD4~m+yWXG2HIhPKQ^BQ2Zdk+6+(m%7?(BRg_$phj+pdqJMI0Pk{GJowMNplh_NScuvW@rVn|k-b5U_PdOX#o%<!htQuF_yq"
    "x~ZgW5d|nKO<HJ$897elEImVxcM~}@Z2i%xiKAmO;m#))*c8dV<QXEYm4;1;39QqCQ-Dpvqc-794@`kLljT@7C>&@zeg6?Y#8}1<"
    "?fOzzgtllz*H@lKa7nTILMja-5d}3fKmKgpEembIBiNc4>##r?{!3>hgB@6kMm{iOf0*qELJSPGg(gJX<_cx>U=nmxKf59~4*0J7"
    "+&Sk~^O@{#80)1$Y5f=O^$RI0oxt&6(?sbc$As2&`c+L<uF8BMC1NFp%W3F(D@#V0^r&+z><IbFK{}jIW9U$rW4m-WH5Rk`|15~L"
    "*&{g!e8(T8f6|VHCyFdr4puOa*7PY=8^B2~I+&)%DC~qT2C@04Q4L$Fi?z|UEuK!xl%L7ygo1ZVyl**S*_YmE`1^4n!ZV+H^BX16"
    "3uZWE*-=KL7d-?UsDLoSK1;5GekkMOxoQOh9l@c|^3q^9&XIO>sH^kBVR!f?a+>JYg;cYf%patdOzN}$g7BG2r6MU+klL<fiJvR!"
    "{$>*BzN>M(0!F9I&Gp8CK+z$;uS~6gva-#P;zJrgR0%D#@quZgU;F^gipjPtks|=l;mmU)!t+L646Bs9BzY^g7g=7egCE#hZ1DMV"
    ";OZ&MOcAEJYY6nsJ2hx-Uydt<Dl2EyNacY);&?+}hG}}_IpF8L<a!6@$SL|l+IH=h3(OA1MXuE^hgCLz7nq}r=(E3|<MH){cOhIo"
    "?=WbkMwTwD8@*fD;Li5~Sk>l#ZpGx!sjLC-66aIbBjyE>=+zT1k0mn0svv&w^I}mY3px$!)72U}ish86Vfp?tRN)0!^7kTy9TOMX"
    "aHJv1Wwk(r|2_pD<=FKBX?ONSdibeoT|rP=m(tDDn<TOc@x=8e#yG!?ETiZh;)U-f`)r0Y#O!m;Tm+w!guXOh`787Rjp5ot6-MdJ"
    "2{Aj$`U2{PSSM8uyq}aN-z9N8^v^3kT`$kZ<uI{`Gu4+<OY~((zK{thHb;lPds2TmgeW~-+QUU@MZrh7%f8*8#(~VowuHx)5-)!!"
    "I&1kq@Zx6VmMz~4WJH9RU~n^atrsonKneOXCXinCy^Zqk_N|Mk5lhC-7?w_yOxf)*PB~jqk???~fjIeFWx)w?s5%4YlVl^L+AdF>"
    "xj9vAXRtL7&Nm7ZbO+O*rrZn)QoGd6)TAc_;)z|sA&gns{8NQ?_en&yHp_KJ_qWSgo&7gKO~g}+IdE4J^V+7FN>0_Pzl}*}{hrgw"
    "LJR5>M^MlwA(|s`ARZ9@gVA_>p$&fN*w#tZUA1SwtWxq$ZjJsO&)!tXqvCrE<lVTFH4lY2+rgNBQet`7NQBflzTdQ}hE9$d`i`D;"
    "97@CfNT<+0p(nSnf~~0}#^zswj77$q>^z9N>gIaz3n)XF4_s5&6`R~z=U3~nI4cj;G=|`TGroNUg!9v#N}4J?gz#fU=}I(BIE{|f"
    "{J*CB<Ib841?VyCdky^=W}Qi%&md#N4uob5w7xvdR1qrfT(k{nMpX8mQ8Vp4&RM1Ty!Jz&s?+WnotkMd%m|F$4xFXRpeO_?mnf;I"
    "lZ$VYM}L6P#LOQ5d<YT0do^dRd|+gkx2!M2t-Z4o!PmawCR*%025b;SMH58iD*Koe3%VQL(fYaTq2GKWnpI>Wu|~F7R!K0_Hilmn"
    "f8~WemsFEQB(7LQqQa3PEjY20nTjg^NTWqpoA33gfHP&c<}G^swFX~&jB|tqcg}>_HY0U3UP>Ix+iitGC!SulLW9<r-paJidAA*o"
    "+LTm;J4y8g5XR#yF&T`~XrU56V)LMoO*M2iPag~pHedo1*F}|2QZedy=yB1K+gp5BMW!`*-B}7k0$coc5p;h>L)I#LJBgYvxp60N"
    "AWb;fTsTqK_W9xqyK9u)cJ^C<CqU^gyW)yUS4(%so1in8%=cRu7hKM0p*Bl%eMK|cC+)pUP5*9(LL49Wm7GYD<C81VJQquXDRkRw"
    "EQ=%U3cAH&G{r6>Nlk%!$6-@NNxmaikp&p=LCJ<ul^Efl*RFX5vGmaknn8?bwiN6;0rcWAC)=GvulG)tmJJ7bNOALoyPDZkW3;Gw"
    "@${-dl}F<@B+&wHl9snNp$kF%f`>Me{}Zhtu@}q~E{Pf-_n7dyW`~g6rc3^zt?iwY3l5yj&^^iCi&Jc#Kq@8Op1J8oHVM#%b+p@_"
    "i%In<u*W18*?TQLSB@3Ydr{HcAJ%#l5|ve<oY#@_gp}~4h)nVMBBL9Ofqt9$ZFvat*~snfd{IqFdIklEzxG%^EOl$#d$;`84|@UM"
    "A~B}MXQnNi2Fb+xj=g+J&tAr7l<bb=iZWLZpEGqTOM{!%0*ap;4iBdoOqw+9Ihe%|BSBA*5HJm;*?5@N!(1Vu*~xL(y%B;jFD@zJ"
    "8{k+15@DWlrV>l7y_1ch{-~_88WC<E>K161P9G9=Ne(+X>ersJUt1zi?ni`5A%F>a2b>M9&f1J=8h$Va)a&WqHcFCR-54{Q!sLa="
    "nFF{;WS&qZJxZ$kL$Sw&3DI?g&_<bmS#Tqz>!s$>MiN(^A55AyOXTLx79_t$t{3o|rklnv2NK$F`y?-tmO~gFzx%jkx$=Pk&vMr~"
    "KWLrBBY0_KcsZ!qgE=uDJO)MJh7~3^r^G%aHSnNyMfNXl4Q(EZ5+2~UWEVKJZ@<Ao&xG_eG^6FD<^=R?qxDO8W;tnFkMTn=d*|u9"
    "E`Ron62RB1Z3eJ#)y!UIgPIM+KB0Y|<_8ft0u1%U(VRT@+QD3REP4Zj@Xc~sx4{!#`Ocah?&SE1U_)y}Rh!@@IhdV1|G_?V<lyPh"
    "URY&}jU*8$$}RMDDEOrt8@pNC5`*2OXGA?SP5Ba~;-d6i<rU-bX)JVt8#6P_{hAt>O@lVz5+b6RK#(0hNDzjYg{Fdt?_d*aL!I!E"
    "`@iWd$DLZLBXj({#NX*R1EEsTjhAzE@1~I$rY0k}b<_fXVGEuNidLfad~%q;hSq$8wC~ywv{V<ZHPQs$M)=kj%ZZ09{Er3sobspn"
    "aL`H?{s7_3*X!*3s?^52srpWMq+ZwWj~Kuafs_UUWv(kkskgjEOm0p{3aC$fQ2(&<wJz4sclM~tl)TBoR}Pc8cRSUB^E|^+6EX@U"
    "yb2&F$|DF&$-Ry;$$m|NV@PL|6pQ*3TM-iGHDicUho4j8ao?Z@%>L{RzQPaKOE0kyD0B3egQtRVL80%=L`jPcF;)}IEc$LiT*K^?"
    "Y$#%*a${W_kfa#<&~`=)BR+laG^p4om<80D{q#EpoxG#t^M1Gc@#M%yy*d5JtMvYn$JNyI^t&_R%&8f9xDeuUi#yXL));^uQ&?y-"
    "A4gl54y}@43A3Hk$1(a*`Z|RXAaO7k2ZccQYRcO3#ucE*LCzETr%YOXh;dmQ4pAbq{z0_~>v;cYI)B9G3kA1dDl#Ms4?X)?`VbAL"
    ")O|a7Co!>pRGj<MeD?NJ<ETZC?`z#eHS9y8eTpD2KJit>fNjd2J2?_(FHD62&Svr{nfm2;e0*Btsz&yBQ^8|H;&>-}rPy#GjYWU~"
    "UliWfSQ(DlCsz=0xduzM4&iwhu49}atTr?+oH~+i+OT7(UZ?X24Je8_xD2lwlebDFTes;SzAjSWX-VMV`IP%cj(dINW@OFBE+&~P"
    "WULI-#0haz%@^-(fd~QRg^mb;%6PoX-oT?6^W>7{RUomgx;<PS<t6m+dPf(|)Si7vnw<~%0jo{e`^k&Z0d;y<9Wmd#-ziJRwul7<"
    "sE(m=IWvcKltN)K)u9S=j;Gsg1{a{AL>Il6{U%ViXM3Lk>IC3=IIa&z=zH?&#nAW3s}Uk8zK*3u!7nFj062%l9IyONS@HcC{{AIJ"
    "KVrcn((;eo%*JrpgUix_kuxOT;&36hfp!56;7ZiwzI&Z@y7mJ5aS5i;oYe3`E>hrdm9|4catFz^$_{e)BRDROt@Lc*P_+Sw&L|lw"
    "y8R-3YO)gkaFpur<o{|n%ppzZVxzHHM<q)MSkBZtq4d*}LVmj(@0^9iG<E#ThH+8D$``%76#Y%P5wipycE4cloV=J|axCb^8|7#x"
    "k)J8<F1aF!Y>H#G*|-9V;rq-072JaW>q>lIxnQYyTC3fp4R8y#Lu&i+yS)L|^qwGo8Mc>|x4K%)^oyEBjA!L4_fm_-p-5VfaBOmG"
    "Z!0eNGP=!Ky2>5&-l820dPvQxP4Z52F_r$uGMriwQgD49P4m#c(;T*qIh@DYCjry{Fv@&eHD=iwGWSb?7~~S7oB9@tIbkyfrL#v7"
    ")~&gbk|1?%#Hr4g`q-Q<q3uZ7VHld@J0h~)j30q9hS-Ea?sBPqTu7Lh56G1>48iLIG=vzxIX;C=0X{ExprK=KXRQA>QDOlA=r4k@"
    "dSKL?=31z#@(L=&qWKaHGMQNqtJ3Y0)ZWHLdX6RpQ%*f;33yzgMZ_?CH0nB2L|N7(a-AzLdAWZ&R+tpQ-774G4louv3=-J9ou+%y"
    "FX_+yoeynTnO+-H_#n>#pK><NiDch!wlMox2QKFx=Er!AEFcNDoQc)14y%Q<B9eJ*I32A2p@KajMYf<Ur4dk6zFN*R1)|_NBc&_J"
    "ES@)s)j22l;Lp-YoUX+e(>XxzJ@$XGLs&iDn#6@Rq<GFccf-#L>UH5L3EB>N;cx(xQ3Z1YOJ=ttUQ35@2JpwASq_i-90v`pMw$m!"
    "0kQZ-pi>NnVvdjpcazT)7tqr_2Avyia?SF|4KF}ey8LONgFu!NLj%I*DsD)FfM$i+G<!*J1L1?$V-r)9{qd9yJ-}_eE^^-Z4a5_j"
    "U6kdDhkwF1xU2;wC|EZ?At^8N4Ij?5&kUN;>>AOM@SuVeW`W28vOETBsa@EjP2xt1g<D6RY}josWLB(6VcnAOWP!h^iNY>3O1GZ<"
    "HjUY#H+3_p6D?7~m3`pAhG$U(tVFh0xM}dw?7`>Y8iG2M52`=FWh2AGFNf>c-pumj;bmwvE}&5<mW$JCO`KfOSOT3FIAq5Af7r9O"
    "M~y(g)~(6QF5B((D$Y>2)VDy-eMYRHIfGDvKQgN0BsDd+Fj!5*9dz!UI;E|rtFWCP^n8`)MPwGAn9Ru#*Qups(m5X}MS~;4PDMLb"
    "9yNqU>|fAvtbrw@np16CI9qWR57wVCVfgfnwAZik?%Y)iZD7t8NR<RQekZWW86a|c&~oe2ZQi|j*BJCgc_-DB!~u5MzPQ<rzBgwY"
    "fFkv@c?t5oo(`o)DzI@B`Bvolz)i1h2ca({xW8V7*y>DyuE}N+<J?6V<iRhRH?`Q_ikIfY)<jCUk%wY@pP>Fn8CSNdd2na2f0J<o"
    "S3xaf=d1{ZziO%%9|9#u{eiiSjl|bHELYwZD<>MLQCH*}n6F|JqZJhCLGF!E#Z%E5EvE{XyDwM)z*HrZmdY<^0IhiFl*wJ#h3zXe"
    "&1$VA`tPQfljj)PBnoEQ3&woHN1N(f_2gBk^EMf|<pY;Ebi|SoNqh-H)`aF+Tz{UiO<dfTdy<Ipgdht3e=>Svt6-u}<GsW~%6!vi"
    "=<uiOpiyTeRhVQH2RM$GHIOE%&OwYGClaAauKM(*J9FtwIRa8Y;_^*pzJKifiheJB3-Lu0w?sUhDfU9AnfI*=L12(Kj%ZW=Di$ie"
    "KTu)EWWs2@DyKpULKU1H(9}r7*>-7KP@I`@SjQIVB66tMbQh|z(Y--C;VThi=~>=D2G3;UTiS9xZvBz`_IN<O^G{z|yNOIkAqkv6"
    "mxR4e3&~>zd_95lc_&~QVlQ*!i*yn?FdI4&URZ8W4P7TY_U?GD{IPeg*;V7Ij2_X(L+69O0wj?U$G)dWeFW3@1+W|}zG8sU3w_8Z"
    "a&e^;OaBMahBHiROeu(Hd^U8A;#-EnwaL*r3jabe)r8y0n`t-7N*kLF%fHIX_d^pN1|91&`$tx}0kbdZu~=n8uS?a>d(yv;7rMWP"
    "ndH5m<UPDsi1+v3DXz*o)PqT<qVpW0&tADVRt(}I1y<?3%~33lw3Aa1Yl`=i%RvijIBHD)tcmvaDqTIZq6Thfs?lN>7Gy8-=LSrD"
    "Pes-RLDd6`QSi?!$^%RD?E{Hny;@f({WJTzT_p^K)2g2B_J=7Ojl9Fm%b{S$4Pdh4@}*{^7*L)#>}2DJ)l)&jhU&NiH~IeuIddXd"
    "J)#!ItU0{+;}&V1f=hHC%2T<hGT6x<jXp5k(1U3VUcL6tiN!33Aco0{T!ew*&VMmo6kPDe^*Pw1fEeGqFqsf$e3+|ZpgAMF0Xhx$"
    ")?r-Fq$-oA3{6W9BU8xi8F<<hBts4`579<eZaI&4%?mRB;q8W<rfaFyr2B+n-CZHnG4fLn(Ul+xGQR;zVq>E*yTCA`U9~sEP%RGl"
    "Aol6;mL0*-`R_Bkfu{~@3D<{=Wi~=7=*W>Ps-4EKBlY~AHBiD%&E%74kgioBGkY@bCvb&lckxGBY-X(-U#po;MI|+>^;SU6(J0}("
    "1atB_7$ec<7dIau+Z8@&#oP~(kMsg@`!gW1iSO4i|J0@fU>|_H8m}Q&l9>Jv8je!TCY^0|IA#Fy^cyiEul?Z-p=xO9=M=)(Lqy-Y"
    "5Fj(Om;|&YAQhMqn)|}YiGm@M%0f2KYxXk(2ewF(W!hn$r)%fM@sQc~!XZRh-zC>9<X5C2pr2#Cr={9YnDayWEW`G0ru+M|3|PB-"
    "v*)P8>~Ll-D)cwTk)nQMXF#6DJ3Chi_gjCt4&}BJQg2=okH%VSTM`lCCZW1_G1pd!3ZymoD(tCi7Y#1Hox@r<5zAH1lIkd(WljVR"
    "rr5jDC+6X<vl@NuEbB+blh2cEhU=2z1h`homxSfrNavv5at)B;FMxEx{H3#~o`*H2l+etL#D%TE*h%;-j$4#MGd0}tsNr_EnuzQk"
    "+XYsn)vo-{%Mrd3Q)@tMfD`V~2XhWfi%ZVbAY{KuAc-bpHDU6Us3I|k&!h0H@-*BbervPVym$mIomjyquMI(XTg+C_+Y3K8o{3Wx"
    "_LT8f0IWoU4aP4LDZoW_ma*m={m^B0);~TVaB@igJ0%~$NEGnC@4<j7xv-hz!RMvk>{~5wxM$|d+S3kC!b;!wEZ~n=!3wEG^#|^0"
    "2PUW>F*zVpKEU@T%<6Ywso&cx(8Z3VWZplz+*ZOtZBb3ZI<D!)XY6$GHT8k6s&la+!CUs+fSe(8z`I<|QHK+#Ia(74a1_U#BDhut"
    "Mav46b3Pv5tFEQZBdVB(Rls=nH;7v0?`G{bnlvykCu_K=s`Ac>|5Jk2kw}_9l%X(_f?=JH4Bv{?xS0XCA%%U=YR%|(xrKG6wqv-2"
    ")8d)0^FWkZmwkFSKf&1KnzN8e@*00lg^I@Cb~vHrM}~ACh9-dIrE2|ypp<sxY<rt&MGBBqsJ1d_CQ1$+q6%KyzDLox>24(q2i#hc"
    "A<(op_{P$D$dYdXn+b*w*;uJzX9kI%M;zv`aJ<$?CBdeBThD6kPPO>^#{HL{LTVtGfYlD?C}+sskJKYjYdJhet$V1I@h`$an5zWq"
    "X;_<<+dsi3&vdWt(*2|K>Wg+I;r0=BxqiqgJ&2KEqB-sGb2&J*I%w}AFHcZe>doa?OAkozIgGjr2VT`GyAW@0jH>`P-joenqL;V*"
    "MM<d+o2-cbnn|V>VP!QGPJ$M=rhd;e=X-PjiWECME+uLn5*m-R-5-UoiBwwAeySocBpP+S4c40I0Rm}2wapQqStl5}k$(wGH@V4W"
    ">TeA0M~4%CQp~D}!Pn<sr%AdV4klZ3Mn-v_x%(Wk2*%=Sw(JP?e#n!r42_iVz@y?>6=yTRJ|%!)8I_Mt#&DDeNIj;U!UNF5g>V9W"
    "hp+u6)Ln<*Hfxo;N%VP{Bt$R;bX6N(7=4m(`y08?-@s;;DY1u8vKcz&fN-zrvV_d4vCc|re#_y__|vGw7?Z;2T~|ZIRz4SEWE8*g"
    "$8w5l1{x3m75FFL<HK;VjY8tl^+9ithB27ws%U0K7%D^9PH%2aXRdV>bKf8BMfiM4KYO?$Z+(8}#wy$6yc?@ad}f)R(-R)#CR?%l"
    "UU$R8s^k}$B(1}%m}~9f)UOl7JU(osebUb)t^VTJsn8)o;Ld(_!&WA_kw(;XOWRgX-D-Cl+_^&$@!tM66DE%Wwb54!DOa53u*R5I"
    "Ryy+qkx#_Az-W#?$1c{n{$7+hyz=Bu6dS6J4R?#E5r1}N9t^aUHbUC(7C^W8BB>kFWxHDTabji49Tv<UrR3s_PR8lcR5-nrU*x9<"
    "1C?^r4^~*ip(8zK<U?NU?0HjV*;cy{io0V>nZT*&1pCz32fYwtnjxwVai<V0*qDo4XVZSKEA5iEpYzTojEJO?&|IARj@j{F-SOl0"
    "<3Ag=OH7Bahf48RiEz|W1icvuYK=!L)gaj3Z#3ZXe)aPvceVe#Kw4Sb@zB6Zp8(>R?u-nOQ-`O#R)`w(PUz~N>b<P>E3y%5d|8`$"
    "aiSKRtm3?SUL&*dVAm{6mZ7bv#PAFmr?uzO459V|3DAl%p;{^zbb(s3QQEB)>)PO@vIiyNCH+wB7$g46*x6bBxZ(AoIz+<fz$x`&"
    "^iQV>lhu;Q^HIzi4&<N_YQ79ncYjd&(zOL(WGiGpzZwa`!P#wH#tp`hIK;U9qd=V7p60@P5FqB5dHsV@GKV@)s!YP|pc@`jzx97s"
    "z}Cef^m8?_=>AZtavR<;5V?;$P>0MB)Z^J}Zbuomq=jkgO8FLzLX=%mpOvC9RO>=azy#~EY^cPi_ZQPjLB%AV5hRSKr*X7SrPX#0"
    "(pV#Yejq_vIb0k?Q?x}f#HtZ4>;w43Zmtg1V0?Qw(={=DO{M~Ppp-@|1NomNukfqGQA8_~fhHpna<RosEd$aQc&u1+i0Y`+3$LWh"
    "xTzYMWoekxYPva>|LPI6CNxiiOw3ns&Ee?7?Lk%1|8*26gxBrRo(4^0pHPXSVf^AW+**J?8+OT0rAuYQ>K~hqZ1Us#zpTT`Ug$BN"
    "t3z3=fTR7zGsa*GdwC?^&!=9(jR<}tK4Xx?*b|{=&wZV26rN^ly>x>9Ky?p0+s0V?xBnb7R=ms%Y^=9C0UTh3K)Le$EITh$ySf%l"
    "n@+_&iIcHSK`{Sa>TYlcTU;<x0QL4239)xp#H6MX_YP!tRM&^1tSzFSz$X1NX#H|oK~hOz6<&K5ad+6W*BpI8B<OLrPlmzfh}uj@"
    "X^x%!jyR#q+oE3TqVM?aZk_SCG&bW95|pH#D^Ok-pz)b5(u7$(HD(K7T;Z{BbX3tAGUV)?Px??(<i&H$eI-zqDlurg>zxo{Htyi?"
    "2Sx~Z%hky-C375Z+r0=h*GIDphA(y;AH8ZF@ioU+1RMjt-`^A<!_>l{X?XPPNM_A#(*u)9P6%r3%-v}Qq4}w)^irexnY$k%B*%FE"
    "A$wju2Yt~e6im)Mm2IRI1wVXV47u`i@Lb|Zzh><qfE4m0-TA{dfOJ2@BEB5}#e2>E*>W98r>8PB+Ryee>*L1Md}Zg2lK-KS-QPzq"
    "8IX*k%C^$gfVaXSX7Z5GFYB$LWqp`k1P~!_iPbftg-dCgOd9(UOMzj5R`p_%f5WHw6&XES16y3a3scFH)g+i%2%3}5D19Xw42yLx"
    "UYB=gR)H3X5{vAo<K<<Ohvu^8zm(s^1_g!WnJY7{VBNVuhp85A1nB_@LGd)2VI(J7V_VYt-Y1L0&Q26IqMdb|5~(DFXESLMYfw!5"
    "AT{zNFAsQ1g!BDbyLUSybs66)P3^I0r8nuU5r0qIP`e8?&M|^`_88@<Sc%>z7%pJLP%gV><9dMA;*oF6z+aTQ?Dyjd19QSn&VK^n"
    "sz%1-^GCd0FeAwC{|<Z?Z)I)y8(Q5#G(h@oZDO}l2ggML_F-7hV|CRW!#X#W{W8G@PRf1dpWGhC+KB0c3@g;aSgD(<y*{vf$Gm9U"
    "zroX|X_wsQu++woJq8RVGBMvHo_dgq!g5sf?^WS}qJqZW)VA&HUbv%%2gJ)hd4ZOMxLJGXzjs2t(&TgpRwNbi0cYS%{XyD<&*EkC"
    "M@&Z8Ywuc<st$7fx-H5Ai)lhMd@uM6DxEd#ZTFY<)W^`$JQOIn%3zC%Hme=|FiO2DCd!deYB6t{6leqJ5<Al2<T2{@vMIkoYNuhk"
    "6}`MioTVQU`63b}z1eqKKtfh;Tc9l)b95oKuNqW_4C%6Ovg@@uaE>KKA`3gU77?Cz@APj9!FY@%!A^!LU0E>wD~+joTvHSu4!qUj"
    "hth$u0w&l-cQu(BwyK8BdrAZH73_<G7d`YTbCB@;4Kq!_S#62KM~Oq)*92j2fFG{l)KYxfwhf=!G5=OD1EUupPJFL{eOOH9=mJSi"
    "S?Fr@I+X1c2kClb$y#JrEldhDgZspvDIVutDL>wQ0Mbecg>5seUsZE>?WlO6YBDg*0+;!+ZNzqU0~{pA{HcSMBf0<P0xBQFZp5f*"
    "h8X6(UYYnM+K*BS(CsCJA;)}mpZdgjJUT!4AaaSS{qKqYu%cK3K9!KpuE6C4rx$$kwbYd)7o4)<KsNRB>jia}(6uOue0w!2N+U!q"
    "Dw`7oCjaleeitFHKOm-73E89%<lY1gOGLKZpL)t(zuu?s{2bRFJw28jtNX3^z~tpkB>7quP9ngsQn4zzb<9+_h6p9(R%?_U)d>*#"
    "y6j%tc6y0dV@thiu-OXbOUafv5y|F*;Pt}aI0<#Zh%)-_$&%~T<2mUumPCQgYn)gnAcq{P@BhBj+b2mA<Ni-CU69FODm-6QU_2Wq"
    "NCtN-RaE23{a~wQzRm%s5_Bnxoo7`7VLR7mPLVB&EUufj1rK*+n=gsS6v{H`Vkd30XGDL!g(qRGr#Vgb1bZ{3D)O^oFSzE0gJh~4"
    "5{nQbTi|qwV=O587+68)BOma<O5adv?9Wg%fI>Uu&ItoNCkc=Bm#_bfsiLS!aw<Kcf!Y}WmRRD*C8sOkxO%&?>Gq}DTY)ER26tCm"
    "?Ra&mgxlPf9AW>kg{vkO*xhvXrX05i<o)(KxiH)cc%IHK6-Tyh%i%6?;BN7s>c|VOam8UsHif`=H6N{$E4(raDvy?sajC_x@MJyR"
    "b#hPCk34)SW<4R2Jo+}}6I8s%xyF=yr9WCYeC|Ujh#8KwrYVu>Ow3!=nq72_Xjm6pHaLN37N*Bdq3}nKsh29e-=XNPR0&^{@KP8_"
    "K9e<r>3;(EFL&`e=Tj@m;)CU$g(b~pgbY1L`A`mvAVO{zIWY2Qwna)7fa?W0vWB}`eM=o2O*VO`N-@@Y9bgz8+R1jUw+UdIz6^CA"
    "l&4Pnu9ijLrn)Ya?H9f~=0CQ<8AfLLK^FTg$yN+|g|w()9x-;LuLKAB=T(K=Npz~N3kZ)@=rC_2Vl9@TuJVU!XE=wz*y9`D`rR0>"
    "M=S`CW?4e-D+5}uE!{h1LUVE3HUWtxBRlm{E=K%Q6qYcW7O7>HmgWNR81;v&(_MDxQX^PBWDKiDb|k!Yi&V?4GTW-ppZjP+j<1nN"
    "hEKrjC8Yu@^%SJddYmbMqj#fM>HCqJrE8XWk@?U8-dvo_&ABHMag)urb^hO#8HB~ADr|uLCEJrgR+X4gq>6K~6vE5<83ON7h&}vY"
    "Q_liZN65;V^1YaO?BT{GOl{o?IeJT~?{!U0owqEkzD7lkY*!`4&uHxitgFoP@@hl$umDJBw+jF$3qY3~7qgwpFnObu)bl#1GLiH="
    "$bkrVNp`+_gS1#G8hsv@Mv;xZVhY$`@4+&#1pA#9T3Mo|j-qySFfu^s=9R$HK^T+xC-E7Ar@NM0<n$!w_M1FS88_uEKfaOq0jhQ@"
    "cNsc~D#03Y%||gpNe{~{4=ti__^c#Kk>8;=HUL7HwG4B6EA6UR13DoZ`*t17`<z?sSwf3^rBZyg@*qx4#tbqtc?k9O!~3tUEGf*G"
    "PtcJw9DpBA)zrdf_%g5L`e@J%!v-~^K3TMBf`TjY*)HfFsQLLei)XxEdUUum)xd6k+KEKh-2D2eK!*Wobr_%SgTIDlsUff#28Ady"
    "F>t-=LKgIM^3YJK`F|xy(L)d;2i+4DuUsx#?Eo8_<JGOY^gom-WS_zw%3z;?QNL}QG_$zNWsPA=rLvKEnPBMQztn{+E9>f3vG)kU"
    "$Ku#anD9C;3#J?Jqoj<(k)D$kKk;pr^f5~hUgrJL={-($&R?5!Y#AOP9X-2=6FC9=Ag$)#JN;pfgvEG$mlz;s_`CX##4;rqzOmMs"
    "zB`Py;yAyaEz8k*OfTW|FI}n^3B^=J7D_qK#EiR;m!E9Z9Q^xdN@|lhGLbS8k7=Hv>dBynkGDVM(mc~J3%Wic{YR$xnpwtaREXQ)"
    "Ssxo2$_ln8T0BHAnD&c`*!6W;_-+jG8n>H{%oeEM5*tOH+9({m7&hB_9ryKlKrjb~mI;Vu+&S%L@|sF+v%VXX0BH(*cc58IT10v7"
    "%|E8lh!PU&O8w7R{++kMZOJ%Qv%{6T_LceVIP?wSAnwgIxnzi{mfUv1G>%>@@cJR<q5vZwo;4-WMGH|t1&SGqT3ivFKK7z6CIpom"
    "E8^4RGD1z;#v2s7|B5%q&9~Xlgk~*OAvzNVcc3o6NCwrWiLi9=L&g_J=poz^6#t!|%mV7oHNFhcpOc-737&)mL)c$Z)Z#Jm#!tyC"
    "%hH3_64Yk-h+nfDRg!E<KbE}n-m<Bi@RcE^;z$4Li!qJBrmsQ;thG6otm^3Pg(EBvfr_GvK20{fUIk0EQ%L)p`K|&e+v+*qpU3xA"
    "JP?kw|1tg-NJ^+h*&9``X-e=_7)n);AfQuFVV8|{<co&K3M@IPz>29AIG%WpzfkB~QN0C9z2_YdflfvKvvscj+<nlG9goK>vr1A$"
    "at~!cG&;DjC0>35c^E&SS5t~z>9F*A$|H&GJ)h+5a}P#;C(P^y0|e$JI{dRHU5oxRl6ww+ZwRaFf1U7L`jKzj1c9{O5z5dv5D+e@"
    "A!{AQBv`Ef-@5kijz0$M*#~3K(e0375!TJeXi@>wZ`qJBmu5>qE5ZKCV%ofwEVBo@s9_!W&IizxBNYSQ0zYPk&zk&6`<-wr#i3H;"
    "Uw~mweW_YSlC6O`YFWKuCjo@*e8~ReJV+8Ldznem!Xg-$2*U<;FHa0~io_<K?0mJ)XqcbUL_Gzd$2YPdI~Simx4fm24SJw_fvCVk"
    "cvKQhmy6b5<`p#&511@_^9&^zxb!x9@#`LTI6Y~Q`Be;6!@U(%2r|ttwzMLM`rA$9-UpS943QJlu?<8_*Bqtf|Bx*sY6+i^`ZD#h"
    "wWnjLWtQ!xf)({}7JZ&6FV_eS`9cr9o-lQ6v{1+5@JqHdKpdOl#QDa&@QmK{+^iS&zyuiM%2DIHzA!?k$|XV9ilUbb2rc#Il#}9|"
    "GB;(j<yLDu$74=u`T}vG6c|{`5sF6yqIO&~PRhj_RryioFTFrFAMOpn<YzTjP<F#71H5kME-))^WnFBk#YI!5?==LGAx}%YTZcmT"
    "p?9E$!WabN;clJ^#ubgJkDl6Wu0${X&~1}h`;Fz0agiOXT+7#a6`kX$2yZe3o?!xfkM)g1g=sVw98^YSJF%39m5y8&weiXMelF%i"
    "z==}YE9=vmh@5x?RNkC$f!divD5c+rw{&^5<+~*MfFED{ZWkN%q$}M>o?WD|EuoC$;PdT)=ocyW(a{bBKA1x=+cxm5?k3<K-W}XJ"
    "wIPt^W?Q>VHX#FeY2^+mggb48ko|4or`6#%!RWQ;%dTkXWh#>mX@`Bzuvm?@b>Vp!JWG|}tOIUdpmUg>*2;KhK5k$q-|HdV?l1Wu"
    "iGZf^^<y4VDttB8-6lnsctqvrzFlBO06-C(#AwtZ67^9Res6%MJ)_b#-!Rw*ZNZ4mi3Qf;si<*++v?P^S}y0Y=kW?MhF<N?$CyD)"
    "8@KT6gtm+8yb9^`S0$(m@LuzbZcwo=5eUR?;QV_<Atj!Tro%<x4J^{pI5;xva|QaJX}ZYl1w6ActfYYzm%BRS1TP3*Hjvlf`s+4-"
    "rdOM58bu;$w1^R{JF25r%12jit%X|LMV6*kx{o_(Qwl7!CJNPgzF-v$0Z`+W;_2rCSQWj|6et#aAu+E=IO_PqYzX61hidw#o3<u-"
    "AzWaP)0XHd4V~EnydBhLgjfsVjE$0NDvnr`#3(1Hd#4!5>A2+Bxx3oE$@7*rpjl3Bx?VNJzh&(Z<5?)>=|0j|Y(S>}g(|9o#IuP}"
    "AKd)d?&(i$22UNXZIXCpa`c7um$yxd<x2F)Ww5sd(yiKNGjp+7rHZ0YN7q9eWXuB?v*jkAeC?A=j1zz@Y(Bp!aIfYUFx6zlYV@qw"
    ">^x$FDKnZ^JoJ2|JAH-<ugBsBMJQHu_=RxaQX|~}%6oLD`%Dh9;Q$(Sn$}m6X>!b}_L`5vx!9Jex3_QKja;PryMGKyn#-Z=BXcn="
    "2&pst(>8?2;q~_B9uy0V12f|#%f9L6UU6iYNy4``JM%ZSUj{b5AL0s^LdKj0y=n-QuA<a`GdgKX^&HXX<<8i(<o*UCs^tf^oV_D("
    "TmA@tPWxDs+tb!rvi;0U9}o~0DYTQ6wKmm&O2{yGNF=Jvx(j*6!S;(;4u|^!9-S_O#2sHfn-aw-PdOf`9t-HBTbH`O5Go+O29H@S"
    "fQ}q%rH)Az<ZJ4p*}e5k2@)@EtQAspp>*SRS9*FlQOJZ)4M)OSJdqLIS{74I=Hq|jHu%%p-RC_@!0MPJ{;Wp3fG3*W!LPR1jiA}Q"
    "v`+SPL@Vk~{?C30A?}v=6}Nd+aN`X~YUEDvc5ezfIxPBu-omwzd2sQ&7CV+R_OUA#4Z2b<j75d<w3VKki0<y~jJYiAsb6ds_&0^@"
    ">zZs=kt@r!EE<f_d}+bCp(Um@uNDqc7hh`7CIvj|3oZR9PNQ?ILj}$iKV%2+Y?l`@mqpb%e#)x^zTgSEv*Ck)%rnQ0=ivJK)6=>t"
    "kXU&Rq~WYnzoxRy9O&7}wQ6r5>ih!K%9rfRgj(U_LJSJ9o&<MF95rxaXqfOSENLR5!Q;U6d@aR5Oda^g>Xs__!#?{OH288Yx(?o%"
    "m@18w`De{?u9MK|9M&byby<t$l&aMDLJLH5;sqWNH%}&tq9;eJo0{zT)`w%$Y6ptA(4sED#)SxcS`6krwpRY97YE}lpU;ep`pwt$"
    "AaSTbl%Av3K9x5a@esi8yNFQQOO2A@nt_ZWb%}LjpR6@5zdHb@Fn!ZVco)Zf*9|&LL%W@ByZ-Z4PXXqr1N_d9FmU}^P#h6&i0Yhq"
    "N=FQo35B74L0j=w^-x06)3S<?#DNMR!z<2fU+HK$Sn)o^x!<wB_Zr_&vm6p+!5d9%0gY+u7Bo?c8q;o$rgXfM_+!0hC!iy-h>Z;d"
    "U~cJ&X=kKa4seJp5VhFhrlDJ&&zn0DgH@g*9dvRVP2hlvXheo?u_LJ*YCRKW@S}G~ow0WiDuxw3eS~plAHwYZq<ngP|0kVN_kCC%"
    "beon5%EriUtUISTHoUh8f$n2h<&sQKBa;td6VIK^Ff!mIQ&~LWku<qlS3{4SkBqyv)t_9jKP|el?<d38y~unLP2MvL^>lk3m4uAr"
    "+&!|>RfnqKOIfWe&A(%`a0~431!`NcVdl8KBOH-;_{Z*L0wFJm*I5iL>Sl1)4vA1;fSKUy{Jo3|UA}sslAh8*^v+w%<z2<R1Vx@j"
    "zT$>}Z=w;633y}_d%bb!855xaPQb80u~xv{>t|$8s6f^@&JVc%44yX*Y@^M)nqfuXFgDCf7@<pGF9<;A?fEbOSz@vs9YUh%<tQB2"
    "`W%+f(gDyua1-f08k%#~>VSXlwTDqMHRkKaZNJmhafaco1;LN-^gG;%TuIQ!Dc(*5@&=cm7H%?xb&~;q?vLR+s;PEl0u-OzT~yWX"
    "{cAZBObQd_v}3bR-0WJDM1GVls-${bGw$fc)5{SlyXWeY-xXG5c$4+mb3Pt*69vk(K+ao|su1f2#9#j``$EEJrVfc{a3;{d=UMHG"
    "13}7Ob#S?sM=jm=lf6B_UU>lAeNBhGzCUck^Sj5I6hIjLxO=Kv{MZd6lhd5VVkw}h%_#oxvhIr&#4kN7lJCW#L?360tU`GGUCt=>"
    "YlYVkhn8Gpw81;MHy*iu3<c8h|GTDXHgx&snU|%C8hhR{jAQ^_SH>;!o@^jxP<_$)JI2t6W8Yn&A4d#k*ax0ruDqsJ5Msdi(@<D6"
    "cpF#HRTVjz>6xpi*edL%M`VKr^zOqgI7{%&m4F!P9YZSb_x~;uPu2=-zw2Aaggbmp`*8LbvgCi~mpvhAYN>lI5cw-{uPZf)pi+Ax"
    "ArAD0s+e}99_<D;nLwj*k{?X^UmW*_pzm?f@ncEcUR`CM!7)c45OmTcV;g_3uac!fMASz!Ax8ED_CY34GqJk>_d_#^IJnsH`Kl#&"
    "70Yt`n#|eIY|(a5udpfgvz4rnEzX#I&>C%;;N7{Y*}~C+Z=3hbEB{dUZ=Vf?@e3joU#eKBf5ykxxp<4RYze}7FWXwTf4Hp^A{-s$"
    "`>^QORpL)?+_;v9o9SL~Guur*@G^RU%n3I0*0cJwLDK^%yo0Dm!AWj|hr|c%g#5l8D9?ez>MRYj(aXI4%H!j74i%>byKe_kGeVHG"
    "jJW*Q>4Y=Z`(TTj0;I=QLo>lKPh%xXXL3h@I<z1`5(?+LDXD=cZC^rNkKr7dosnVd{<<{oVJ3qW+N$KWUenZ;MibN|u0<p_h*zh*"
    "`Ib+bB6=i8tAf31-DFd$SEw~lGL`}l>dbUheG|<AaFF8j?*I3=v$$`JtfpLE9Wh<2k|xq9KcvpSJQtR%^AteKhg&;#Yc&*M$4%Is"
    "(!!`ASIqezS5khRTdhGVMD$qbyPm2;5$0`x#Os0PJT~(hoE|V*dP1eFg7D2U5xz93W;`v@-(UE48!mL7K1=mGb}AIBr?XOoarYh;"
    "NxO5PoltmB_4IhtRCsG`raURgd^WlVUVSA$%_nm>y715;dQ0DsfLF~p8{O$Qop9%)BJ;P_sv}clyI5$fY)q|xw7HhW3hLeNE^7~n"
    "Jzfy`3#c?Nmq&s-*<6S*RuYca^UVKz^nBwFV>j!Rq{-$lX{MS!2=#lg7Jx;pj!M@NkC|E?2+@U7z{F7bGONQ7@X2DKa6%j=?`~Vk"
    "`MY@0rnU|ZNjIJ>B4bFB-9c|omjut=A%%jmOFE48EX*m+c(+(=vU;h60MuE7Tmw)4UXfaRMQ+@H4MO@KISQqk>@o5*VS3nPQ+s7P"
    "ue|>QYb8U`*~j~oElk|`(wTc|lFBIfe@ZOxYxVmywjs;Dw&jrS)sVnr99Fwn?JjnCF`b<3c;*6azT~bG)yj`9sU&NK`$+gbFfOr_"
    "z#YSPeISKA@6F)rMzUV__ZhqSm7R8`Vp9weO7TXMUHIYv%=q@sL>qG#;b_NjOIsa~5G1ETmX2m2JYeqLbhgN65X&lnyMbm=MR{o`"
    "7?DXS-=j@DDV7Ht`t+T@BJDujgNyvVj`T^>F%X9UkV%{W8J3=g%PHZvGPgaOe7k4qKMWU%ruq?jfWrecquOqco<+^+VSPI~yW!zq"
    "jQCg40CBCQr%+B4gz=FdpexcCWdXcmUS6V)04VO#(S(reL;$<t^-|+h;nGY)L7Bub@xGZ-Z;Ol7AJupf+~pdtCq+HsqdHvSpxOz^"
    "k>gg?1_8&&w6kiYP1x|)sY%Gozlg)SwY{;Vg<FHN4z&@{xc<UHS-v?o7LVySPs2%1(^ab1#6U*SuJBo`H~dR}oMQ38>xB|QGn&tG"
    "=V-~ci6c}`^L!pI6#!cVii~X3-K=Qis~-A7fa>|uIEb*8wN?-`FfV%Er;~Ghb_@WxLeEBdS-7zOCCHl|$0S_XC<h@A@>J5NphC__"
    "05!*?qZqejM#=7iHa{bF4=IvM96ocBU|!9rmJ-6%(D8%OXO8(jCV9NML-BJBpR6!8StCIsUM1~5B;`ZpH8Fbos%dNVdMiew?K*S`"
    "QdHei?}+{9Q520#*a8s{{0TAx<4d*9T`~><I^4&89X4!O1I?-3`*yZOTGNu{ysULuw{tOP$D@l3YXFOZ2Mvd5-o$XI;vd5N7kSe&"
    "3=;u-i+NT8y=~w<hVAL;C)KLdk&4O*cV@a!Sm4rbZ!{)4ewz-Q63Vzpx*`;3Zw&4>D5wZ~i`-Dva86+@>hw0^E0%IF7}NpmLZDl}"
    "4GNcST-3nt8BGNz*L5a>rDJTa1`hkP7&3J^)Hx?|X#)iPbW0omC6#07JET#CHT+Zv<~ot9e*=ZouYjk(@OvBI^D!EZ<v}yX&iF<V"
    "NqP~AVd-bEhs&DOHyd~DCWPvGO-r_PPf#Aaf6N(E7w2Aims(~g%ZiC@_ZPEx<4E_)az?{r>03T`ks)BE+X9(n7e#^+DE`dx(a#hb"
    "s!)xO;f1;!I}q?H=L#GOp-PDXX|gpx-Uc2Bq<cnKJ1$Rl=xQU3i^pqzI<mY>Sv_Xrp<ok76W@1KM|JBYEZyI&cuwyT-so*GB&pM>"
    "x0z087-#%6>2u(mmq`uGH`<6QKpTUphSM>;d>UWVr#DPk7y#7=ZJgxFNQ4)$JR2iT;yB6gSx3j$;YbfN*Tu|2x6Y;enG>lB%&O@N"
    "EQOa~Gq2Y7)-=jTxxaQGIV65c(PK{IhmZj9N;TKe;WNR(Xi|Aj2aUK1I&?%@@68xCn-U_6kYIp~M!*q@8W0T@yCO6fCUAQ@zy7>s"
    ")tnx`Z#u!9*i4L88JXv}InQIq+u=3(O-=fG|K;IuXE_Kbgkqlzhr`Z&AhDeI4%fTDSdkY!gAP)`l+!IgcFcpjh!aTZIr*#~0z#_%"
    "Bj_G+R{Qkc`JPg<|3bxHXMW_cXC|w>jB1`b`W6Uf<$&-HYKu<szvPdHt*K*_vzG4Z$|vt+?b~A!MQp#Gb(WYGd5v<<&7-HEcgMlx"
    "twQUWZ8zPCT-C3qaro%zA^G+$09mpIw$)78LkWT(QVgqYxh*fazpMHN?{BIJHa(w8J;%(y<LR)~%9(<#5~#%3v<`cxc?&|Ad|OGn"
    "ZCw%FDvt3q4I&S!;tWX>T_muWhl$cmXvC&umQ$|g<=EATiup48`qZNg(ug#Ds%nCF=4QvchkKX#%dT`rG)G05P_D1SKM{?Yi%;i6"
    "wu8%S`HwQus!Cc(0&&w}=nmv4PPkJ)$RzHuo<7t|ZWv#YAjSG*tv_<bcK}%)+~1*Eyg#<Wt?yB!Z`-U%81q6~a$E^Y;e`}MK}DNk"
    "@TUD`MmDfrWVi7c?Dfxy0)OS`o@&UxR#^TRP?<JT2lruCzrX~Cn?{q2nRB%8ADRx95tDMJZZR+#jCj7opU4s2>;#j2L)^5`fuDs8"
    "yt=C~^mii!V5-sUbo?->8+%jbmOdgu{AmZ~y|Jd%WBjiO00hA=Lbewy@kFfXQ9r}9(a2oWAgttcz_ol%koBW2rY*$L@qWLmyr5Yi"
    "bo@N=^y7ryKZF3A5m_A6UWpalr>9)yRRNn!Ip<jk`KX8pQcvrcZl!k41@{sw_;%rK->b?v$#odTE4CEWK1>PPU=7=RWBcedD1a&1"
    "Z=TLTP0sMWLZ<D3vdI&2K;${3$OpI5DId}drTF+0-GO@dAnaF$85&Z6i@JWhOY%TZ5s3t1@$P#dXC9Qw@C|1D05IQwK%hy)%gp6Z"
    "C`5T**i%ypMih<GGrqVdEkME*cOV~d6K2TW$XsTXSQR#lNm6%O?j?}kcf@*x+nXkk7bDx7-N~68Q1$sUc7#yZwpSBJOq&Rjr`5fM"
    "(2=Gh1DMAvbEOQHOXzcIeXLkj0OD$%b#w?E_U#G^4g>$Fb0|(Z1FJ@vj1V$i*oyd;oOtD!35*@74ee=n@c*d9FajO?AlHE^hm3~X"
    "^6CR_7+2@ch!=G#m>p<*mbWzhpKxdiBDa~MT$Rw4sBXq3&q0h#<(VZNp23UR&Bo|*Y6(3u5z$})XcF|Gn}36z^ry3vyKPUB^;bZj"
    "lFNGhb9L80S%2;Z8@zYw%p$KJ%AgEojxrPp5>sN*>$Nr6dljSSLd4<zD5FiW34dlu9<v2#*t<rf&FU>kEz`#%eGWH|q)I!*qKun*"
    "p>*PqXzj*X)j0e*24{IWnz+7ZB%CieQJnz7H@;pa5xhHT9KNN^T}l;vwcEH0wrw@LONHLy0Z64Lql%m@^WSyJTtw}FzPbeqz87>x"
    "R?24DC^)AOB3HrIZFub|YBPMQt%_+MGdaqG)ws1SRIMfL3<JVyt}Yaly+?1bbd5_!ReyB&=<OBU$Y~`zUc5DSyn9drt3G_eLJepp"
    "|D?*mz1xG8Q@RM;N^fup{|pAH7kVbji4%<l((rA@+3%^ii^O6B=<E2^kcZWo&+0f|)e3P#6Cv*o03OqB`F(rUX*FoPKYWLt`iDX;"
    "n=V$GSMQu|YP>;1rh~k`0yMyc#%oaGxW}s~!Z3o?ucUgmP0R`6+p5RpUsv*<=RYKj8X)>o*m)@vF&731$4in6q;(Lb_sIA)#Ojd^"
    ">y_NCI&#pG=9FWL9bZ_1*qbb}G3W;Oa$aQ<)ln(ffMXkKP52iG6ZMT3_384K!=mAF+{3NfOc@D~d27Z45Oxv1YHybLAfceQWvVt`"
    "Ia<Lv$a><xAHpW5TnYcB?62rw1A`yR{ScY$RZV=A)OUs`rQbDKp#^YWc<Mt$Tf2nvA^9o_A)EH2z<J)JMZ)mz5+v8I>=ZlDWgm`_"
    "hV}uncPmz>IWk0h2pzUp`M*2iKeg@KGL}?Cym<qy2j5%W-`}xHDFa@7;+d5#meg=hKp`&QH2Q2VqL$C$r*DTq0nusj6F12%zpLDI"
    "bi<E%rcMy|#(n7m&?dvYzse5Vj*UI`D3LaXM+IFa1MPf|i#d!eJu1%(H^kA>WWm;JYU6f342RF&I4@eJ02$F*Ke^U2j{7YRE7s#b"
    "$ErH{7y=gNzKG*Brq|4gB@#CE_=NR{ImENeKS{>|3}*@zTQ(~+LFV9l&e?=0-NTb}2f1Fk{!;QQ4PevibJ10JiB^bp6#h~EC7Z;T"
    "03u!6T3zJN(9#&nhMrhUAhixA#T2LDLqcy~J1JGBj9M0RJoPsq(WN8rZ0)I6qov<uXxSQEVWM=9sZwMh5%r9hk%)J!0_vRlG1~eI"
    "Fqz+ha@iLYL>zz|%Y^f!6Hp9ZB(I$L7Q-HvNhwQ+P|%Tl5_fI;2`?EbX1yL&u)d=nVW@jdi}sdLio0b2kWoI$i1ps01ST@VfjBx%"
    "h*~9ZgyVgHM$j7TM$5d_4OS9g_zc_Y{3v#6LE#n;-cyG5RoHG`kZ1Lv`r#;mW}9s$7S<oN*EHe#W5Pfw;^maXOos`*IZyR3S!5wD"
    "zt$Qdl*lqf^3u6N{W?NR(EPPcg#D*b{U?2R&W4OusrnP8B5w!0^LR7^KI#pjv&!jU=wzB9DlXA3jQt|)MO-U!t!aHx?1IJ8nm@IO"
    "f8n?n^OHW<tibwS$%ImERpqs)1}9FNaf$vYmF}dgAE{#>>_t6uAtgfgS5>jW7S@db@^v)2>x**~*940$(^N_dM&zWSl;8bE1J~Qm"
    "Ba!&C1$&)&uI|b(fE7J&hN>U%)`T%NetyUzfTh=kx!rLy$;wF#n6*VPOZ^&7C*T(W?Y_Nj6)ia?p{dhjP?H$*RcC}erXgkItOxCT"
    "k$-SXb<Dq+7Bem(Wuf-8BCGL^Vf`?~9wD-_aQ$nkoyaEs57zyw>qfPJzg-;$OY-z5qS1*KkuG!W{(QGe5Sjcr8uVMWR74!S1A~p`"
    "3uP5+F=#4}G)$kodEcyM>X><U1NhgyZh}U64Ts$BBRv}m%DkH-Pff_fQS_g$x&1zj-0z1W_h)GMn3YCM?SL)NbImrf*Im|)3(q?E"
    "y6(ROt7eQsMom)cjs2^Tom~OkWGPo|M-uFAgwj{o$Ei^Vb?r~W2>&HqzIZi1eLf)La9t*mE?d;j&zeO8c!N>X>^pTTH{9u5+CK2}"
    "bgh6_D`j2m?mlb2yQQ!gi%8i;8;N%o%|uJ^ZHg?6B-x()P&hFcuSMLwhQ<<Hw!yMnF|1`+ok##9iY-n+II9^tu9;vXcKX(9L|IXF"
    "lKl(2(0&pp!LTOK@+dD-WZfnhI1eo!2~4sFbOI2}f5l*XSBI-BXz;ZaR?t#tN;`e=o>QnQ7fMNtkm#$*cl>oU{r@L7j7sc@hTOvV"
    "5k2DweHN{XaV&cHr0B;u5pux6NrBD<Nhw|;E=YMOKxB)(xP#Pcy+cnLN0NPDU~x9%<2vi>|EdJ_<l-MJ*@+$$`w^tYN76^UAdY&?"
    "B=NZ}h8Odj!Dh&2=h#<s?uUHDE^Lebt_wfUp26K*estNm*3`Ua5<fesLP}=p;_M)4k>j1FjaL1k^arhza|PXfU=Q&MW@kD0QD*xk"
    "5$Y<Du2R+=s|dc|RFp<H7rrkbYqkTTV}xR(9}J4y7<RFpg|#5!VYxZ5(4U9CALg_zw&nJ{R~)%D$662#KAieu+TVSeobzdtM7^=~"
    "%uNh&D9yUcsc3JNr>dVnE7?zBhmawxuGPY1?ta*rOp<<rGr2}6nm09jBnIvAQ0^1$f?>$rC9*la6^THgPdI63T;v86$>C}rrtQG>"
    "s|s?){4UVy2|v`B-aYp`7`87vlnpUGihiyve(zmaE@6RvRj{HN9|hEmy3C=!tJp*^j>nH{RRj^*Wc2ju2*g9qP<gzPHU<M}@N3fk"
    "(vV&DRs(rsn^yNnTi<Lj(m_+H9@jF!H|v?hJRju(I3RtOpd8x#eUV0sZ(VTVY8}%aTWp`7lv+DglRai=IBf-DW?KY#7_qE{${q0b"
    "E=VQTO@qzEQ~P8_s!-k)SHP3HEyt_98#nUe<~G$gOq!<mt%8e4B+LIU%ntq+E%yM3K77Y&;n=W@IyAo^te2WG*^)5?b%=_dI1%ZS"
    "C3*uM`Bd~3r^9Ny;0I-ZFk0N;+^!FLr_n!^<}z(U-gW%EDbYZXG~2&6X@x*HhXctTQioYquVz7c2d{sQ9evVUe;}jjFwLW@y1Em%"
    "ro@DUteb-WAgrabeZ^M*T`=v=Y(5CJ3om;uv}dcq<j5vW8nlf9>-`dBUt9SHbgtz8-#X{Et$yxP{+#jPE9d)QOwXZnf<iapk63hw"
    "pzlOfZAs=rv80edBoGd>yp2(PEo;UE0SwBvm~+g<Gp0$qh~DXEl7M&BZXXmBLbJqgMsl^9Ka3VbkixyCc&<?<ab#$L4i==iJh&KI"
    "y*RhsC9Jg`z05t6yYrb2?5|VItIeln{fw)Pg`b_6{cYHG`lg})f7b(#ER=t2!T=3B(W1GStMoGQUpUF)LY@0aku5W=8n*8`xwyUx"
    "d>)Uy)ko5OKY~bmMb)%QUqQ2Dmoqxaef&W(az+(_Pyg2?fk9$JYBHQT__MrWU`1a17Z6Qe0E@2A@1UA{0BU2c?a^kS4_6O3e%Vh-"
    "3_2FR>A?2Edvl_?`86}oR_%?428EVTuRJBPI0R|2^XS43>gqQdMNu*NPYcWk-N%Mouj4@2jbthgWwt_NQoNUWJ;tJmq+T;iXMo=t"
    "*YZ9fNcc(1l9uPj5E5bUIcxnh0zsRZW7<}{WIoEWUJq1oSFD$OZ$zJke=Sgy9nGvVkUE9zdW_l#gS1jOpIzju;26da$4lbouVD9B"
    "PP%b;sl#qD+2d;za<x{^hi?Q<H$%YkX<l%@T_#+&UHt=miZypE0{_Mhw`gpO$jD@`BcSDFPl4tL$KPrNjuK^F+FSjn80Ea-L?iR3"
    "GvK@Ek#BQ<r`AlOV&7|tBp$4aw%c=+h>y>i>2hksKQ_^<3!!1X7Y&yX<?M!FH8BUX+tRhN&ifA@Ft454RPm!R&ITO|(YP-|NoIMd"
    "@5rbUQ<-34hf#yrwR^tYSrUX@4z~KsTtS?g%MZ(U(@YH|j|kp*2p+1fbTT$E@<6#pIv-7CAc%l?^3nCgx@LgdYH}?rbaus&L#Lzd"
    "w9@U50Ykr_tM-91;AD^gGQ*DuI|A<dy4W<$1if#bsd|%^AqoIjUv$y6kSO}Il@pcL;yYvFv%mxmetWP#QB|+c*T`5FWsKrSdWoB>"
    "OC-nzZn<oT?mBC^(W0>A%BWnH!rx}U6k;jZi_)vlx;cjxxAWNeMzVK9&O!;k>^|*Q_?N$8i;(BR%fnGEPQYFU4zmQoaTgJtNhg$G"
    "zz$i<N2;qFs{5(+%$|i>ao-7qwF$pUCR;@wxBa|9IYwn|ArC3QLNoe^!P7pjKvBi+*kvyOzzrOrY*8QoZ%5O_3&9kPYgt>uv~N`f"
    "1F*rcd*q}*kPalk<wu<uK7^5tx1_YB2%T5rmmJC|gW+|q=@zTy7=j;f?=tPc=r3kCMxfA(M7*!<WH}d&<~&orVHTxeP({lCqqkQs"
    "rJ*Ww`GKOu^tRJK`Q_u=)iqu|OLPlklwFsi00KRU4wc<>8UXX(g*P^=LyYCP!yTkO5iD7JYhIjrR2natQ~GFVA+XvS`||SZDx7Gh"
    "vgAW4aDgn~_zW5fy6vFA`!c?TAcPdPsd4Zgc;6{OZBzyq#a(5@`b?ARJoDz!=HebKpVZ<Spb;hgpcfwCYDNT-YiXTA2UuZ(VU`00"
    "OK=<vHa*p3>KX%|eKhoyC55;;$(7z7>^BaJd^9GTIks#4Dww)#wO0&G&fEi6$sReGdCQN>*FbnHp0Vem4KlK|ye)TQUGIWKIHF}7"
    "MI^)p)Ob1zoy;ci7{j0yF9QW_JopwWu!pmXVF}9|abv)oQ5dKl%M>*R1Y6FWqn*2?#Pz#I4=7SX#ByW4AAqf~frU|l<>Jn>5Sdv_"
    "KsGA&&KWmIBpXIKtdN%H8t8nv4kNws$iq-<OeEyILSf_U9dlg_vy<OkG)E7Wc*Xb0S_918^sZ0-TO=XSCV|#_n*r@4!S-C2v&!?#"
    "#3rOwTb0oOAPZ>fLed~bL0Z?;rCeJOha~WCYa|DXRGcS*P!+I36{)B?FY)Q#k=?$l<jjTq>@to`>>4imv<v*aW>I6ywL7VcKMA=w"
    "i4b2{dSpr1ix^0$TxG7^82%?2RN9UyKJv+<X)m2fx;T_nkLq4V`CbJz1KGD-jV^3ae{i$wB7f!5<!K75Z^`caov$y`VX5Ba$Rh2`"
    "uHP6^`k)5MdN8P-w8Ab!5x9SG%@dqY?!-`vpaO<?a}YahImlKN(Vr$k<{*(S+~o@BB$nYT9dtuQNUE+wH?+nOl^aL5v-zizy_>u{"
    "15OM^E5M-AvSR;|+GOjz>UkStf#>beY)pn;dYY$hGIxRO%INkb&8R1N<fnzh6EPaZyrB7Jp>OITLUG?x%)c;a{StifC#w|CioFnr"
    "qT$bKxwd0qgcA<50xtavONq^m(af16xXW41WR5lYHhYh%f^iM+Ay)_dSfS`X9^hErT0xLNdFwE`{AT-uQVijq4u7Uwf*cNe{C7wi"
    "^)}Q+;LtPZ`OQoGJVAC!H&ovit{kBU0idUeKKrh8UN3uK3CfqB#kes2&hF&U=R*sT2Q~Y=srRr;<;X-YUzFjAyZBgcJHmip6g)8-"
    "n+i~u$EdA<pK@MJ^`2ZSTBR=hPoK-b%rOBZnE|wA?`Vxmp2yOgX0v1=J5H}W01C`9A+(|qZ7dYLrJ&6=!J0ZU`E==g$Oo<iS3SNr"
    "1%)N+4O%=?T@iZ2EbxLn&#8zryb;<=CPdUOL&Li}h<J6-oX~Y3B{yk-4>Ed0Jr-6XL6xELziv*nb$jWfqhTc{z8e1!Sjk4Bd!)zL"
    "yyl|y>!GxTc^6OXuh7u1RxUv24tJF2A-TWFt$tUhS<dNHD`45#6Wbf?jmy*AT`f4}aY5Hwc7&kDTU#Xt^-*H<aeqJ}a(Q<7rd6Fa"
    "9jw1gPD$WyGQQFzA)hiBA<1=^B_~v0I1nZjQtTsFP{go5FhW))eSs1QSI=~Rf%LNKzvcNU_wJ;dzwG5<f`h$0)~qNrV_m@)@DBtl"
    "626Tw1kAH{R2S2(zG<eTt-X(#<Lns@*FqGVb{4iPB}w_dj9076qa0nWy5J*w1Blhf3-{L5Z4kED@X2>pf36qSj@0rv)Yix)WCso{"
    "S$dNrDzi&qQ5M;1_|K0J*0Sj2ERe-Y!xIwIKu!6eXaAYJLMz8?P<=IHrfJ=T>w$B#SXiPg@_9f7k?o|!oz?&_N28DerW>`$K*SV>"
    "J^cXCMIA#^_<9N5_)+S7dfhmqU~7a@nvdoBGw*tzVWk6U<5Rrie%fMy_|jeTxVm|uWnWZi7H<~V$@-2WACWaSMw69f<cUyCzFD6}"
    "jt0}le|C>=6}szw<S7p4E=Q|Ya+$BqR$03QeRgTZ3{NxV=fcAk8*MBvk5&Uw>e^k+s?X2H<8k7#Pk)0$9iFJx&OHy&TJLh)@3R-;"
    "u5CK!(>S4vuDsy4*@DywIbHjfF2E$m{9}iO#X3AdrPihX$lZr8Ym+IGB!^yRVJg6j@Qyt{aGA1IS(>>pIo$zX5B3w7J<B<rW02$x"
    "IGQdBlJq|~Ij~LA_i!kdzBV!TYfn2mz6`P~HC}P^u*&@D%$Xowd$fpFtU=BHq{E6+Lqs~P^P^a?uW_Hit7;{b2Z?~qReil6xJtpC"
    "c-s-Etqyv2IKF+L(Gle}v494*V&p@?Kr#Pc6`~M|U~v;H15UvN%sakA7tgh**Cu{jX{<)DZD8wq=Qsq;pHUfsf3|xAG|@SMopy~="
    "GFe>OAD14mv+(2g>dT|sNrqyO{l!R{(KG#bubFf;&!!~(hGg*!qGRj#?0A#1G{7n(>zmXF0`&<n05Bq=*E$BP<B?!1@Mb`dU=Vc)"
    "7vB?y(-Z#d{aElozIlu+wZ-ltNbR<KXI1VJ9KiUSis=$q72Hxh7T6(4q0yF6e<B8uthD6(o$s`~f5{KDaPqg4+HD|*7N|YKTImqb"
    "Djs6&v(jSD^*6)Cf?Dql%kOferfm=32gj|nv35pds%PxEqHXo0n29(pP!WKE`ce^(Ko&_qN|gqF!UuZk@*wA&Fn1C;MOAD&t-;Ai"
    "^ki#a_f(n$<t;9lWJp59Ob+p{4_cKQOJm2ag`GSNo=MtAbFW67nCJNq0|3M(%h!@h$;Sc!2dIB4(J-Q?S<uimRSNT=lddx!L{Nr;"
    "wK7)RnGQl%N7YoN-QqBnplXCtWshl(!;e9Es<LqmLMqr)!D(UiRe@s=wNxtR8$WoRl!LlCq5asw?sQux<hrfMfsn;5$~^}~uKA+Y"
    "R5tOWxM3^X0anjK;po@>&DYS%BFXIpTF5o~%k3s=XSAVAjDgs{8&;q1T!(AXERgddK$ZG_QW+~FB6e-b7e#9p&2wMco*ifWU}32v"
    "MECoT&?6;V{9Dm>p^$XMWk8-%v|4}&@ZFL$m-3sc1M=g3hZtX9*!;MlT@sIpGK1yRT^ScJSX2Cy{vv<)j_Y1DmOVN@a}BU;(X$Fz"
    "*3z*zYub%I+gg0!Y2ccx%aP7sWin~ys(yA{^wK8j0J%JZ11Z5;36I|$N+wx67)uYXwX$arU-S3IqwV@C4^+3VG$!dI-qVWsf33g@"
    "0O(<v1k0RB7FUC3eM`TqRO0bbm$AD)`Uc$U#(J#(!<!VpQpI=ZF!%+0x=>Wy&<TqjDk=Fkh)eBWcFLK&e`Gge3I{Pp!K??l)HXOx"
    "n+}tJ)lOueXvby%{w_U2$CrsYKzEGwE39_Ay5%!mOzB1C{TH-S8Wh4sj<#SEh;Zu;YJf*Jn9qwW^g>evol;#H%CF4Lek1YRmjPsI"
    "AEA)H&hGM`DIrlaz+k5YJg$n-Eae(Hi990{-`zEmY!d>WA2y-8S8PpvqLtT?FAkyHoe%$19#;+UqGc)$iF?~r0LX08i?+(}n^_Wz"
    "p0xPJusx#(NYjwOP=RM^`b>ZR(Brh)spqm)rosTXP^2aQZW{7Z&O&pW*9L!CdJv8{m7-_F^I=o4Gg3*I?slS`O(qJpu^_9A0j)%!"
    "Dvp?^n%EYh5UJ#wf=@!|o=6KYF_9WftJ=-89^~bObQgS)%2a(O95=~EU_2!g@`D0G_XbA9Lyg1l^|8@){Z`=U*-Cncj_2alnqbm&"
    "YOeNqJB>eup5||$3nsM>SfodhfKn-NvgB9>47k`0%g1q4e;n1Td)v4fG_)(c!?$f&^Xg9ch|^D9sS%-RbAIWimN+7XY%^{!Xn(<#"
    "@81aO(AowkD~V{^a!Xet0;?)P2$af$&KHNa_6V!SVOR5d?DYbJd@DQC?Ldv`B65XlP43M`nGK9B?Azdv(;a045tOMQh$&tkD8Myw"
    "5agH<#H%*pyj4oho7~ArLKDH+$dCfc_B{<ib{WLlHFY8O7Y45R>`izrfA1dZ_}q8{S;0sy-jpO?vI@UK<x&k2wC#w`>fI#2qDYpk"
    "39prfwf!N9Rj=w60Kp#>`&_@0HWHKt#bLF`&=SmofZERl$4S(IB!V9TR=!fwxpSJ9xCkxd1&GxGcs>MO!^(MXc;4kA?SN^JDZmCm"
    "#9<GnyU7*+KeKG+HCtlpW#Y%L7evqHob8pKvqs@_sG=3<?AwhfB-f?!=KxQVu{B1rPMZDC&cTGM64MyM3HUl$iEJCLbSP-2lYGq&"
    "cSa*fA;?5gHIL_e&o<;AnFGc5C>4XIbr6kno+PtcxMXkK#ASTRQ<K={0@F9H{fMkBy}xEXQS+Cr;O|$~U=qB4bq*wfq>3u(#BP~k"
    "-2&wIW5%iX|0y$=yo^z4-KAy5csfiF)1GNE|7U}iJ?j>aDe$HQcKAQWpsL~Ik^L^GZo_D4x(s{0#!OA<m7q9q=}t}oQ{9-o+wpl("
    "x(PpVYj%`)dpP~!pG>3!3&uR6KU<Ulo@|MJBaqyD92MNLC>E4tEj|bF3-XXZ<i#4LEs`L&-7&nQ$_C4S(i8V4&motYUgyLcr{|<z"
    "Tm(Qk;djUpomNoX3rKT7=7SorH;Pp#2aAUa_~EPoy%C!Cg?JEhLLOB@Ke-HMvJNB&DdV&s8sm!8*UV9f*i*IwTVPbXlT&zu<J+EB"
    "-Oh9hRA#kfv^K&?hC&;xR(R=@&+VN#J6eePx$8XN69V<`rU%x3h&;qWZE}&%PeROEk-1+TrTzo93ak4*7W8t3WI=v$aBh<M5F1r="
    "Ki~`|NPmv1V?;5Cj9L1o>92WOBvOz+K5@sC1OI3k!OzR8by7cg*>m%C_8<g^MxxpiKI{!+eWkPFT+Ldu35($O5T(Q8OdH|uC`D~F"
    "R&m`Ri&VbB*%h@X{y6=nIT#5_i1W>ITA&=+yE(kchIP$iv<X}*B``=J3XCWxGWKbhRzF5QUGV6jwApHK{=65B59@6H1Jsx-K?tkD"
    "yB}~D4xr}5K1-~iaW-yog_yfRVs6#$u=?jC7ZpX_!~@(Sw%|MMVtUg}oE+(|$rrrXMTYD}l^}|XR1z1GjFBZ!JJ0y*$5b|D#sp4q"
    "GMbvM2B|R~Upbu;LvOE}CJKtbs$onSgh#!vR23^uD6889d{;-JzSFpt^5S>HMMmaR2mY8x8Q=7+jo^wG`$};?H0oy9l1>AusyPo>"
    "@y!MjKY?g(e}^rT!?Fv!F<TY3#Taw()&ZCd@CV<bAd75#%zH#X)E*#;b>uMyKhIhnTfP;xbOXT;IRry|8=X}ppYzBj0L+$gSxs;q"
    "FEUD+XTJ1$aooAO>XrYNX6`mVYKIRcp$ha0{aO*!zRvVThm+6~+k#8Da_cgxH{y&bC!IQ)C$B;K^F4z$(r)>u)_zYe{Qp-h*%!!1"
    "fK1vqjx7!y8fC!!<|kRvEo!X$Np82E?%?d`ELEv{Ybe4`G;|B02o+!GKFyPsf@_zjRMT~#Q9iESx0uU6#y`CdFY*^AWKzkyW$s%|"
    "rZBAPuyha(6420sLls2V%r4I*)K%)@20pAf)G+b2>#jg92_KP4Ju6Nz7PfW&(SvW?-X}aFe`cGPaMQf}?)5%*{UE&uXIpPLzUUVc"
    "p)s~@1=s+`jIGD{*u7}3d}tG75rjIm_R1+UWb1_eV}rnO7iX2H9sfAu2Q_(erKA&7Na%Is;UD6%s@1TP{Y}2s_RuzdTJeyWv^T&|"
    "Nu1;{MA&A#oHvmVhr|)-xjcZ$>9qhUPeX)L+Rg7VVQl({SkIXja`qozavPt>Ql!3axQQS`$a%q&9tBXRk0{4e<SA9UfuG*VhDO;t"
    "FWj&1w9<BL=vxr=XoSU1)NVg=EaRa;s=Usp0pJ)HeRlA5I6SrmgAZG|YTR{dw^1mXx`R*wtrR_V*J_WPd!G6Q1ZLKUZHd^mVm2L?"
    "#7?Y+fHKa<LVg;+^oWAr#<1~<4jD-f)Gz8nh`BJ)`&OeLP2l95d@<8(q~8x%bLa@|F|{v^2@}}0<N4{{Y3ra4u<R`qs0O($7Av~("
    "0Y?UjYXN14A$W3wS>Jp#CApzW07WLyL@Nq3dJXM(79$ImG3A{?@JEAloDeklZe4r8+Z3}mV?U9lNZbcyu$WydXPBB@m+#iVs1=eO"
    "1YLCAP<jUdCdwNp%H)C{;v)2rffm+lKXlVB<nef;`qId@pi(nv;(X~A=y1{fy~mV;ycSVo0FH>2Dr-qp(L`I+{K>n=t`_$E6#*Yh"
    "I7aDC5E&7^@w`WF;H}iG%`<;~5O)aQqpv~9x73cSrROsPh{HbOaj-I<7}>5W-$4ot$?0nW$i)(%{T78u82F?w9X0*EN^$Oo{B9I5"
    "IL#6MYwv%Ai>vI{89)&_XW7+f%CfP;;N0r1eO>eLUPNV%zGevGK~7hLaFUr{T(qHiWyKy$zTylbjp4+?)PhF{yUDDJe|jK7AORpa"
    "sb9{|^Pc1N0l?;fPiQhUQ?55;^c4d81M+JcNWjg^=HFd3YsEv>a0){Z<PfatA>=Q>f-^HsXIxQk=KI_QAv`J+h`Zb+S_R&`Lf4U3"
    "xN;+Z-XV>(?H++QEH$c${OXtP{{-&gcsQs@%v*U#cp71jkPa<q9MLfdbb%F4*Pu2_^!ZOF@wkwlei36Gh8@87NLq;U@x&Uq#SY>W"
    "?03$(v?SLy<td5NdF07B?E|n}yT9IU<{YeCS+Tiye=FOU|34x|aM@yQ#aV&3k+81sxc4PUQdtb2BUktpFrZZ}#PFfY<5-vx|M&g|"
    "(#jMzTFKy=eMZweH36Q#S=6|~Aq%<stp3&@g*xuk`Z9kYeS<T9msZwjd_77JvJIr%Wqmt(;J6U(!06a`7E}_^`ncQ5hh8P->%I;7"
    "=+9T!=OuN#Ux(rxl5IVj3RAasV&E|$p?x(MQK`69B!mg?o<+Wn(?(#e36*j9%_NwJ)D2MvEa4%Rl;F@dCI$+kD_+Gje9_^Ctli{P"
    "lm*0Iq0|!~v=8uO*zwuBOD{g!0UK$E^OSOJeQ9Xgz^L__H~zdm#;D*2A$lU;j!@?{{NbH+xr0&=Hai{HRqX;rm;S~P02yAg@Q;p_"
    "{@5~|V!aUYbU?cPf1N`Ps`|7GTMY1OfvmiN##jI#_IYGNe#C5PK~6wj{R+2jZG8yvG<zUKKDeW9IXE`P6)70L0%+CGy-5f4ft23W"
    "s4r`1>dLHI0bx~@=)%Ez*@C4aqD^9Zw7wK_9xXCJrtU<6Cd?Vlc6jd;e*vpsAAy-NBl&H)C@fLVU`kW}bBKDLqB5lCybF6uT(x$@"
    "FNpB3;mf)SxH0L{k_oWCP-Ip(t79m(Pvijb!!@D<Z9UL5sxCt+;A17q`4m_Aa5|W1C?B*v1?gcPwjShQiQzXjXST*2r1B;e=}G2-"
    "DYpRH>~(>kMJQmajeasY@f~+$6#=j{0wF6LZW^WeaQhQrxHL9#y-$cyduEdyoMKm!eP5w75-p9sAy97Cqe?`yoC~a|YP^WJ-)m$_"
    "bI67IT9r<N-<z!B$oAFQ(xk}=@R@wK8rO)gRjGFKisYh}+-X(5g8;<n97a%bY6|ymbWoI5L(J`eD1b~~_^<|?VYF(m#jU6CUhurZ"
    "LTMJ(q`z&p$o&@@@obgB%nrneg$TMZx`^-a0Mr&<)NrjEUWrkqgldB|s}aOC5kGN%Pv7*J4yEvkI=~6p4%tHHuK6aVJ?GTyKfGMn"
    "RxG+fS9*@bd67dDiW46{8GCj_6#MS2R_`+`f-dQ3V8-%95g|wdm2qK%gloGwVOKwi^`X4Dr0^O_vv&S<d!=a`U)pN^wo=&GYZ0i%"
    "$uCCHX;Rv%UGlOXC9T}joF@Cj-%4z5%V*c!FjhdT|7jTnL`*N7xo1eg3;ecAarr~)@)PwB2|@ap4`0?xVO+n!yZdkH@wmol!1Rvd"
    "nu~_H_%)@X@V#27%Jk`g+HHU{hJI%LEiIp|`{U-??dAc7k|iphTErJU4DPU5{rq3dDVthLQUrNF;@6#iCw4^kUUr4NCKT`1Z`VrF"
    "^m$*t^17DbaAqNr9&$O#yR<v<Dj?$BiM>bD%AZh$T}ruun!Dpr7KLtT8l>M4e*qtaRfQW*!{@^P-VCV*)Y9ZaN$~t^UF8NFe`o}l"
    "`C2){z6U8!;v(YZU8y-n0P$;jIW7u!$I9z?gN0)$w-7GPuS6%bZ>%jP2={r(Eh%`lt(@e}=CA`_BIN&zwAD!nojHS{C~3^mv()JC"
    "NDj`Et<Mo3_r*>cP5thgl!y)6j*hjY?$7UG^_;oQsab=X2;8Zuxd_X0_#?zxK1w;l+Go+6$Jm7B8^=#xMC<tZ{khbV*;49VtME-5"
    "1XK}r#erddmq1(x{VA%!0DK-7F|j*5!NTupb@s0Jyw0TuVp6b0Dr7Bhl-U7?7Rl395vf@l2>VR5Y;RLY@i<o0KY_E1c)H;H)5I&)"
    "%$$vjS^Tn61s92|)g|DPfA8LSMDrWo%Kj&9xs8duG~;QV$nFK6?((QXo|EN7QuO*mD}&_vd`2VwUz%AR%g_`~M&RF{_{ZfiV@f=0"
    "W@%)%IE|^xfK-pvwfmAbQ}kv`j;tjVEkGdY@*4sfVc)0PI=~h#_5aVvf`B`N^LcB$ie|2RUi>4Q0Z9o%9{<z-?Vp%aN+B$Napqb0"
    "%e`mBEw!zuLphu6%;TJgFUvoCvAHJztu<GdA8i^hD}erl3}|6}Q|ia;{yC2~SJvJ6h#8TL;`AnL`t$&SQf??$<VyS$r#-YqwmKpv"
    "90-;_11l-qY^cU4$6DUFnFDo4(P>hKH13c&pfc#0qu?i7WDT=YRQL@H6F@Jz4hblLsElIzCGA8Mlv58-Q>J9-KQF?Qh4J#A`uhHh"
    "G+--*u7YL}Wj`2;V@?F+C5M=6%2!X5>5>UV5R#B1Q~ji;K7(CgVTW7f4zI{~x77Z|>J3rx>MDI%WWgrVu7y=-!<{sqJd8B>79kGd"
    "Uo`3t`tSa9obQXKy(aun8V>&v$0PVMckOwz2o1RB3_kvbp}ZWX{L?Gl)dSQST95J&?VG_T=@*{0JFD+qF<vd%oWBplwBYq!YRH5="
    "i<cNdf(WU9rf-YB(X@mA6BjE}biZ@9`K;P(OXab$UjrV(=kWK3I5TTa(7o{zpGk%Q6FA9_Qzc0$UiE5W{@ebu<Ja`HvPGWTydq-9"
    "kY{X>h3~f+m;sU6ZOl;0P`uR>^f@C+aJA5<IcP1s0@i5hMsrUnQP_2fkrZOs!>D3(D}9_o=i3{%$R4BAcRN)h;aew@FvgR7;3fTf"
    "D$PtfM@E)Lbq?>?gE~k0o%-IdR;l^Ws{T~89`T}uF>gGcx$oR_1c<p%EY!lI%>|Fpv}cIkYWYg|TkQ#$ZD(BUQ=;%5IOS^LdU_z#"
    "v2hu;58SioW#V>B8hrsXy$BUn^nso+P>p$P#ZRo<c0L5yeWN}(TuDNh^h2UfnqJ@9z&IB!+B8Zm1jItzQgT`0dM;{7KVXQ1U0BIr"
    "W2t0<4}t=$kH)&GV>88Wv=z5^oXt|^9HpvKwFX2{beJbBPOOPpx&H9><m<3SJMPuL{kmMD-A>P^V4ujAzz`i+YuIlp01t8@Gr``t"
    "B?IyiI9_h@_rhaQh6c_$El;9iDyc#RS-DEUiBwA6>&naxFIS88VYu6`9xs{73|bcoOj1;@Uxk5aRe>LeD4b&92@$rjh*1`@i>!wn"
    "R^to))$>R=C7Tb^3`OCG=e2Ak2@BcmpMg*}g3p3s>b29!`@t^pqe2nOc-AjKnBJFVk+G(}2HRK0aH6a3_4REYCDV2gqwVE1R5Sw2"
    "X73UE@$zyy`ZONssF)0oUQE%unm4C%5iq2yUW7r$nc*lzHlwr@Wey<vQA95lz5TJ4I&YP-SKVldZL0HvZq@3FyISD+8z#{jxe@cA"
    "#Doh5u7PBpWIA(H&K>l=QHd_^xGzlMX8&mRqhUM>syL$3+L9@6Kg+9`Nj|P}ztP78(jvJnE>6<=*g#wFy$|iW+-6)j3v12kgezJP"
    "FFoi`qVjs_a;rNpgU5n!lVkQFdTtB5Q49Z4%8vNn4zhd%mf8<EKC8{M!?JY1;-&5?yK#6Pz}0d9>*baLDwX&Zj;S%j)mFV^r7N8Z"
    ";ifQG>-XL6&c+l?qJXQuRJ63H=I*}P<RziQ$gpBb?&!`;=;>~Tq__dV`9B~2`&d5#f5EhbzG8!$;ZkgOu%qLLiP%d1uhmJEWWH9M"
    "ZP&VT$Z0)GH~E3+sJX~<tkX~}LxNOF3lYVW_nJTC(Ej+O`&<hOqOx;3G&~r515A);xV&%jLXbvpSLPGX_NWi({5pTk!=QHBI-h%E"
    "5vWY9nN2)QsusS2G(~e{G!&zSMZ>$OaF-_2H%JUyj(A}OO&KL3k-Uwp+1V&t9Dbs-^uItO7t1;Zx0y-4s#6jWg=oGA@*N-HJJ=Hf"
    "qzMm{;45CErPd3Ow$44?VW3L(^7clXcmD5S|Ka4j9?XCa&qaoGfLi4ebxEjRSaDvr%m~=dkdPVP;a6|-M4I7=1d4Z}7e@bU$45s+"
    "%y2afui_R3q_>(R+6-Qk;hKNkvrfU?;!|wi!(2$_?U&ulrR^vovP$_x*c2^8B}FDy1OM|Rt$l>++DX5$({BtiNqz_4Bh&V>7a2XL"
    "I{SqP_$RUnCq5U(S^*FhljGl@7IU@;^Y$Kvvn9C*VJI;<YZWj)gI~>LrH$%vx#1C?r>zMMa$nr!=7JXv#p1v3m1bdZw#K<rf-&3X"
    "D2&Shw6c8Dp7jpHA^y3hQ{FXR-S28mZKV5IPTgBnHEUFq95~8eSX2$frgkWS9hVgAp_{)oyAHGaLIP`b-8h2~eQL4Ur$x$pw^GRp"
    "j|TE)&8hB<Fyg8Lp9wU4K`j?9FI?)%$A(c8=ffjPZN?Jrq6cYTYy#5mI4###1(!5Tut`pB@46KVLW%$h(&#CUr_Gg&Xd84pYptvU"
    "o1?`2EaZ%LFjiY=E5JCHQJ0VaoU8y_wbbBtdkD$OwjU|ODvms{`UOWONf82*g8DHXCO3hT^g4>F3^k~kW~4P7IbNG5&q3|Pl7C%C"
    "9CtQsbr`J$$Z8pjp%kuWgJE^E5>})0R3&|{(9@t{!O+rBua{5+1Wc;(Oi!-kyZFBLIa>K-*nCBEKn^k^6z}w82EZ0b*u@(=QeZ-S"
    "RD94?>)~hYwE#~_Bf(|*9gMl(t`ZVPm{Xb`(!W~}r^5u=p8O?x3hXmty9szN1;n?90w1a$r`;U?f0|p(2Y6&#u<3p!if?yvm0Hh5"
    "A^f011LvV*l&-}Eoi-+=++$F}a<^Hp$@37C%dSScYZ)LUrZVa6j*r)=328z(XKp3&&;6uIIZ@e1*?4AnT?)0c-c%At#XBn>%(XUr"
    "i@M0wEKxflDH-^k3CfXs?j^Im$S9Uj4n`)ioo__sDz8B(^lZ``=A|}-Z0PpvApV;!vaJFzC$D?ds~WfpH?Ro|YXfyYQLn&Q+X{HI"
    "^ONN~-^wBA<DCt0I4l>e`F}M7^M$B?5A^V@QFxUqjc9Cj%SVn>nQ0mJ;BbtjcFl&d-;9OkhB^D0scaNf?Uh+@@&RiQ>E5fe>Z(Jw"
    ">BK1=k6;Gu-Dx2;JspKka=~I(VinU=bfR^?Zzs&vu#1LS2h!>2#8#S^*|ztg&S<SiH4HccBzSxHSlCowFL{zfv~}7VL*lz#H6e&+"
    "aya{5$AWl8LfIJhkYbJk0deaX@1X|L&9G9&lE18QSz;~BVxhzM+HNez+3lF9%N%w+9v)TF(FDT)`M?iD^D<m0{Q0ae$#_#`GSa^l"
    "DJ>H!@g5mm%B5Rt#t>C+l8Q{p_xmB}Vd_;tQEG&pw-~qBn7pZv)G$I-gyI4pwt;(8<TqWyI8Jg9X)iwPA*fNj)SonJ!s)5TGaC*I"
    "^Y~fF0)AgL_d@@v;s|AE;g8{YP0j71i#c{Xz{g!6z6X%ila_sqjU<(g*+w0JSA-WoQCs<<^tvCt3m(bt1Su3&adj5sAD_aO@JveU"
    ";CjNj;1v>pOGC@7k>OPGLC+5#vwsg`?xq(t{vwS{wxNnZU8F`hh=VkEK=aDJ3P!<zPLcbsLXxh0s+_zAfu&leCx{S`bwb4&C0zM-"
    "dQNFgN#qJT6`(=T9M>M-O$~(!dlE%Uao)Wa9i~u7e;Pj0z)#(LVvJ5C&HZt!`8js$50ZUwr(DD&)Bt>)UOtpt;m(|pqAbaF?i>pL"
    "dCYgPl6{L^q{M7P|IezB2LV6sKx+h_zNFh70_eI@(wC`fqxB5be_dA=>D-`+2=m~_2p&H?FsEIeVqfFz2z_o>4@#`nQYhOc1oH%1"
    "jaM!WBGu_EkIalZ8<~dCXeBoK(^^a)AS<tZ98{~<1QNK%)8D$8PuwivmAt<>xpL-zrZ8N`@Pk?vjiM%>30>_w#=@<pTAI~IK<E>?"
    "jxv^q73Z}XW42kTip-mZ?WMUIy?YGM(%4OQlFy>uWtQIz{c-uXUq{3DaqYKJ8o03ij1=TZ*)lMyyLj{EIjKZHqj<3?u>;XWxm>1>"
    "hiAxsDM}l!6=9B9*WWsQ@R<q3Jg48B%V<&}ENr|PheTgUc9PpvfT}HzP3E6stG`oBAZ`(8Q~{)m&#GK9;DD8(|37A-0$uuv64Fvx"
    "U-Su;Nl;GMB@|XPtI|rBM>siHEdR3J$8Wz@X-%ejy35?RqLVZcXZRA@1dB<JJH0YBw;xUnis7%X_hVQFEgL7ARfm<A20-LoIdFZK"
    "W!6_qeGXpnH^%%~EJTT9s+GkgSdf;>w@m;iGIKZO+<RltpiXq>4eoypkT<yhfi%-IcC2eTOT-f&ot;BR9#K=k8jxjRLoQT@#kPV-"
    ")`k?1|0g)2ir=Ea@UGKCHSQZIAr|5S@h_FDT&qHl6k8KGrObSfN#b!IHJe$FQO;a&iGtM}a-bFDsaB-(18T=;w+u#CsdkQ28ZE`4"
    ";AM)R5^c^UD_VAvPINP5kgn;lqCj>XEfh^pf{iLuJ;^SR&O<4*c^41?$Uz*}<efkLAYKwS`=&hk&h4Ub+_fx`ZxOP}bm<f=fj^r2"
    "ok}f}-8M&2Z1H=WYGW!+sec6Y1@6Bu!%=eIKOC(Uv#se0vfoa`igRC(`DkpTiL)0YI>FCnCm8k=>u88(!~~CjcVk(g#MK5%hpP}r"
    "FCy&0b}xF1qa<C9IL^iis<1Wekj1-?sII{V1th^NATu`hnMRA&1TNskE-Hd6wEqZ1+dbS0Xv^U}jL2a&;DIkmsLyt(SN`1_b4KKP"
    "KKvkbq~f#~L-A5N{~8!-eeOHFNq?q_p1XT{_U9E(?R9m4^@lSeh$!H~c|PMIBcvzz$707=4=StL=kFd6RsOZH=mZw29yR;cAJp-x"
    "Uta;@iuc=nB+_);TQ?_wvl5HjK8M16^S4bw{mE3^i|crCOk3ft0Ov8Y*U*m+`WN0d2*8sh|5yc^vC7a}&x%!gn$JXV{E0D$gX;Gr"
    "NvM?Fv2aDi3QPlmZqji@-O{(`s}1?_F6j;zDupoE$j)k#!G*V3BA~D$z(>k@LjrQy{oyPsj_6B^2v~CN12r>r^U90jUfD$Ouvo@q"
    "FglFLht5pwRt;!DT*b>Abjg@C0!qD}n=cD<++A+VTmZe*=VtGezTb{S5d>s8aShz}^tSpgC$%rW`QW`-7p?ExiveG88W64Jb?d@<"
    "FI9BRqFZNjjx~~>JQQ7c<)Fzy=jdvXG1w7RcK9;q|Cgx$AAo>Xq~7m0p?FDEVzDPY|NgmC^ujM`%tr@U(bidmR9t!y_*BCfn<MP{"
    "aVY$C(4fG+u;+lof!A&kD493RGR+l(`pduD-yYTM9=krqKX?+~0~R4UUBHwgRB9KEU4aZZG(_S+KEiVF;O^Yo$K*+MigZ5B6w|&M"
    "Dgts-NpMfrW>hITMkBmJ$fTuS`eTVd552m5`$7QT;WR^GLId=bH*?Q?0(EBSHDw;<l9(a4<?G7i!>p3qFW7S1&Ob(hmG)6gc6P-T"
    "azU2|AK5Y$R~_o$`V3>=8fU(rFXa#9jkqsda94r?Evl6{YLxg?Cdjwlk4G=FzXi<ROHwRBeWEGl5#<4`MK;A(BkUC65FZbk9k8Iv"
    "oAGkr`Sh_sJ^ihVsua~y#$`$AX0xT!8*MVNvzh#X=@5D<vXHru*r^R2mMDm1t?wKVlt%^?``ZV_WRgw%3#|WK1`N;Ulj<+1Z-hK0"
    "`1==<O&>RY({(c$*;MG7CBq%x3_+=e`&?ZKzkMk03J-!IW`?0VO2!_{g`T8%D*K`OBXn~|{+TMec`wL;OjeDNrp<xJi<Ko@_^JAO"
    "%ifBWoa#lQX>6ZUYd#((fZ(eP`^~rip(HrkfoHevivY1Esz-ELJRy@vw^l*qwSWmE{%%28;DI~hrPD(%6Bgx@v#`M+SbRpTz9m<X"
    "@Hq4(8E`!OlX+M+pLrst%eCr2Ia-NUHDxVQuJ>b7YZBCfhzPeuWfZGGiu8bAdK%-0{t-&3-Nb<}Rkw?*2&AGPQGN+vpcDr##L4rM"
    "Nr&AhO*;*&*dH}Z_DR+FFuS>C*u$+ozJni_{As8EsP%lI&1sX%q)8S9GQ<b)Gl%CRV${}CHuOHDqXAG>2!Fgbmt3p#IVbQb=?b$&"
    "`!1@gy*kQ);_Z|_DTQ!<WPaQTUO=EsC_XD{(??1*5fE^IH(>xQs@%YHdi(gXCa~eA<<-4fv2B*P?KZB=uh-<vhvRbX;WP7N?cB|F"
    "BiGM%4z$}RvVFQtNsx<BYQ+nL*RLcY8+kzL%gwV`B~FP78#DI6g0|FofDJY&_<=zy0}6=l__rnS>FzKr+A<=ilQZ_mf*J*VInxSi"
    "16+#eMs2g4BQ%xKR!rm=2eW8?4-R6G)AU3#a#j&yUronc<Ts8waEM$3*nUmTB_;{=@d~q)l+C5Q@-0$n7)7|~l`lz8jJYQ{3?=;W"
    "`N^JWrH{!$G@5(RUj``zZ)3V_J#QO+M*zMl(K~6c8J%`APMMc^W+_~Wm|xAOSy`VtR%9<eHUAj~T-EstOWJX5d?eCfaWbfNrs6cl"
    "QHjH>2kmtQ*Av;gotNhK&}Td?BhGv_;tScPPsjnxLTHZy*9=7n57_X(6Rs7`G!34QW^H>jH}kv@>25*>nbjsuh0#SatuS;-{s&6Z"
    "M6emvcpwiiNyT<n^+^l2ml-7J_I)VKoWNGr@<sQ){m%}`f_PjC$S3K=IgGjxyofSN)e!QqC|2-qcmUvu#u2eMs5+Qe7y^&B@}jrc"
    "GiI>j3c_9)`m*YPlIW@CUZW)fXxWehami(3yv9H^>e@>*)uZ#J+8mq)MM=pESlPoi1pA<k(x>$mX>{Zp0EiHR3nCdR%I*X3CO>)S"
    "h`K}`Rbc8g-ZMmN<g@9KB)CUS5)zMX+FMkoO?n#!n*E^pOnirx+YPTWkac*<{0?+(%UMC7eqPxL{TNNn=F`3a5VqT-TIvU49jTv#"
    "-zHHzQT<^xz@I`zUUlOW8Oy-kO=#sjpD{?>?uWOEW}6VmpK3e)n%^E}Cd*OAB;buOaEIBUKSM4i4bI@msTl|!1Ed@@VUzTXO-R7Q"
    "PI@Pf<znAsOZG`xU>QS?|6o~E5wZl!e;ZWj6cfIB!f4!h&950<x;x4syDL4JD|I?5tdg+3#>YTHC-IXRO-U8UHNdF%03yow2rvf_"
    ";!dk&mqKG&O%1T?1a{JZ1z1^Pl>A;JW_F<f)bLux_C$tal&3ZX{`q1$q|4Nqca;wd*1l~KECm|EPI?<hV|nGHQ3YwFgp~F=9IvlK"
    ")@Tltc<YjuudI9}SRzlih=W0fS6<$W=;-Am7dg{WR4*_7oEa`ker*cBNHBpKDGovYZq>Ig-R%L5Sv1ACfWqU+QIQ|w>GbJ?I?vn8"
    "@aDjb0=qFHTE^p&{2OH$WO*}v{_&wUbckw%TS?XIi}eJP@r{enmlVFqQ<aSzzA?wv*HuAYvn=tro~p1D;>>$kxNS>VVgRdin!=9I"
    "^zG|kTqMD7+fHRtdX@pXuo+jC90?|!HfMtR<2upmnNUpBch=xf$;<84ik9u++W#R;W_u}jEx8k5(vS(ZU6U+PSaz_iKxw`U`c5X-"
    "C`{vVY9)ne;lJz`UdGi3*m8W}-kFFPJ@e)!DkKJ```r#fceR8=_P@u}iFi-*L{GlDAUzs^e~Nj=cQ*)w;t8Ml>8G#ruP5A!7D#>5"
    ";t@k_l^^KDh@(+yar~vkl#(=3f4F85EYHA0b$2StgbTLI!*%I>I}AZ_9RD7|QH>>R-8Hd}?x$FwOh-9N+QJZ-ak6XD_e|fY$putY"
    "oljaMROl%epSXsk*wtw=%P!QI^xuk&VncW(Iv@{aw~=5$!cjj|-Ce<Ma9tw}7Odvq>i2G9q^@iQK3^&#AD+Ed5=yX(m6P<}OkCjt"
    "6Ewf%Uj`rlk<r)-T&||sH_jPdp{O?6R<f^CfnFn&pD$tU%Q)fMi!4lnZMS?|RXz;Zz&s&*WIU_ZSOky(>a{pCY0?z8Acl!c*qZCK"
    "CsF%2N?qX=8ZsCQxO~eyAO9^}o%~&;KUq*pz7fqPdyB_1oc@C&!2q+xxQl|Varfz!?7Bi^(SnDQ#<b$M=(f<$%HwLT<svWafxAVt"
    "QQFf;)bv(Wfm#A<WJ${$@An>PmMxvf_j-?JOfWY}3v3EC+zu9u%trm}O1oiVapoDG^xogZtQ`0owFv@YvNIJI3T@{@wDv$|)M`-&"
    "v{yPaxYigzfhKE}EM<B2Ywu5~ZBpWk`u3>1cTVvpVQXzD4?i!QmzCa-R7Fwt2VS?h^&WgYA9i2?C4U{4%tZSRiy_l2D<>M<0xB_F"
    ">%T`HyzSKbZOpUre)vj@{^UYvZ2_avfRG~)>M=jVQ`ur{TTKZYkkyVa;Oz7bmbO@Rg?7S|+{(%Lm<ADk%(1g1@=l~9ICG6;&Ne2!"
    "v}rP`KJTSDX6Iemt=h=tX1)B$UK$zNVe=bjt;cR_Q)A}At#?|z*d+ycTte0jH7mC}8U=n51T(J{=n<u^n0u?muV>76nd1;o+?T)$"
    "tN#0p!RvECH%LHXO*B+ge!oCS+R41lRujYfK3Z+Fr=~!MCA37u$&VfAIPqQ3!?-nwD>N2jq#u~7)61nHk>Wyd^uh5l@`QnZS}9$g"
    "K63yqG~cJF&iTscvU>X;dEv&A60Z0mYr~{Cu9%a<hmbFhHF8T<6xQUVa@H(c+G0u7_M|VXFjG<IqQY?ine}6?x&`vPS2uh>A7-tf"
    "q{}n=H4#1?nXwhYehha`f2;R-*$G3jF>X8WQOR#54q6$+^H-WEmrso>e+`M{LSXaZi*GPR!z_%b&d;eq;pfNSZ!5TK7+N#Ut?pQ0"
    "VbqzaAjmt{_EdnZ;5h<68#V{q>2N)y@hjS?CzMi^n^K!eAm71G&ZlL$vghj9ezx;W9>$G<$x<rC1MB4s7Ozcf>7QgoRIC97ev-Jo"
    "32qr&%j51G3eIZASalZ<DHUvAJpuC^mcqVB5yR75?6pq%ZWNlLm5Dh0=4c})a24sqCo?q1waH$IV{aD6_~V&ZGIn&`YUA{=<)Z}s"
    ")eKo4#pgmi1keFE+7tRF5bt~QX4NG@KEi}6&TeIC7Hk|3hjx#^nP14mu3uCuhH+7oun*$$jBrf-JL@bAt?rF^(jAF|5hD3cCw+PB"
    "L&U+2j8eJrQ^oRE9_YNp$J>hHN|Sermxh*Yg(c6xG=5lf6V;u=V!UXBlynkTZWsMdgoh8GLN%Nn($z1&m}7V%4g;mIQDMLJ5Y@A~"
    "hTmh~g=T}DIUpnsCu`KYxa<;paN_)hbL?NYv`Z*_D7%;)mfr3qRKMfH?1ajRB0i^q^>{>Y{)3TEEE<wR#SLS9zdINpN3h=_5;;G2"
    "v-E7f>Q}C;4<~#}!+n7;4%AhH!ztR6^ebh4dKj6^TIOz4TtWnin*`V91kvI-7U<n^hT++K4NN@woP`pzC9G@<B8=5*9c+tE@P`c1"
    "EYKt%T#yEybDZQA#6^irJ94<OpHug~{}~QTl3P7OSwNyAIUiUF_bl?;{|u(*gI)jI>>p0Q6`h?(h>$%P)}k<cL@7^IDgeFWT`0%%"
    "6q;`o_QHV4$vTt8Jdo*2ZeXCAm$2LxDl<!mt__ZKD5%Lnxy0A&Y-@XKa8MzLg@Fy7Hp7R+tIHA*^_8hqyhR<MXnW{w$<ViIaxh_v"
    "22#C)Cy91tlAUFSswP9`%k6M_EtTtBo&6}5N4kXgk<Af7MbruFz1Yn~aTYsta4`vnIaw4PXr@TBU@TFRr3>#CM(2;T94OS!p5zrx"
    "b|N-a&mfRhB^?rW_NQaKHV4BK_PU)%_1grYfw?oP<dWlEd@44f201-Osp!w4tq50jjrVS%dp2&j?w~P`LUVVT2gJgVY|Sq=P5QnM"
    "l9OfCT`G}}ZU{V5GI(*w-ijR`SCQ%#Ra$hUKpefM{I@%AYu$C9@&mV*KflR!hYKzaCnk?;FD#bpTT%QbkjK!>o5WPcAxXwOTN827"
    "o*3<dF!CQ^>U?t?T$g6~_hEHW*kygeSzVTqe}5J?`TQLQY~!fYo&3K?9@Q^JJ{eEe0j-egujq|iF-cBVsqs?6%(<=6X1G+e+BA|8"
    "uLU`7hYe=ntBzRg*ZE^}Z!{wC9$`}eg~$6GThg07I#$FalCW`{dD>*0!(!JD5WwLCN;MUwRq`H>nxZ)0z-k(v$54{VelXhOb?V2<"
    "26SWpR>~<oA5v{|xFk*Z@VZ^cl(%~zOfi*0P6HA%GF&MsHgI$p2gXd23d_(qp8yIbby_WxM^u)bfqW$t2zLOwC^{<RdC~#!l6Du6"
    "RhKgihW~YCFG_q|goeMez$zmWgP`U<Gfhv9w(leZgYopA+w&1oZTW0V-sydejVKZYf8i?zw9<7~w6o16znlMoXYVFF*=&*^t|~|Z"
    "5UYI6nV%sRZi`e?SNo-puF1QvPP`*0Ba=`@4lG?q7hS@L!|0Erlv+^u+LS@yH%&#@?u8mhY62&*?Zz0wDreJO#f#HudK(Jt*cB@l"
    "WGKa(`$m1gUg~y~!TfpM0?UdsARqhxaXGosI1`GU{|{1j-7x2!KRAO?RtjoB%v}>Fs(?~sYi3x;nhOjGUX+D0sV`C(D}ssJ4Q2av"
    "N0@1N;YrL8!EK<%Q@F6phVBP^LLwcuVp|d?k!>ol3wvEDI+A(!T$*nKNdNWcfxUL??8<%e%!#K}g9ydDIuA&{i~MEe%G2DQF*rYN"
    "4i+wqX5y+L-9|hPD~0SkT{wek6B2eXM83k<v3RI^1{>?5B}rPDm$D#tQ~!9OVDXr{0jN}}hg+kmBlwaBhmYqh2U{%1&BoIv?lc~k"
    "W*cAxg;JTDb)gWK2wQ~top23m)2mF-dj$V9qRz}+Pk{-dx5HLa$fw0mi}Qm9V32#CX$mno{2AAe`%9XSbDUY>@qQA&TNrQC8sa{w"
    "baX|gip{O<ppEAhC?4zS+!dtO8UD<_rM#}dXC5SwO(uoLp3VemM<VH!*^A6Cv>aq+ms1W)!S3+KFa7Jl8#W#XQV)wp@)f4*1D^E*"
    "s+ObZaghAjxsNnT((DveIG$enruOzvX=*hM6*g8ZVU+_JuBKbG&=QF>5Lt+ktotaBtH1o7s|?6wO;(43w6Z<hGDGONay1)~GLM96"
    "*YsrU7aSKrxQc=Hq0yP{cWoAcY;LTK2ghl*8qk&rVCUo5zebvE9r&vZxjJQ02Ai@S93OQnnVDyF{52I7C@EMmWLB(z8KSAg{ETVI"
    "MUzvGLLcvuRJPO-e(M&cCYl%!2%wcB_4%6kTEcaxkKABDsPA0lGyv7*A}A>8?vW7ihl|>qPhJ|^gfNY^AY2@j5}$QTMq34>X<kev"
    "b-f<FG#btpOvtWf!CK2A8d6G0Ik{xZ+aeP@{6YMXPK{ud3IG4_n^L@>IavR^y<lU_T-qgx#Y$<3)#VZpla|X`DTD7hFPKGqtdku)"
    "K*L;5Z((H(Y-16;AheyG_^Kr_$vvSzi)yQ^q=h?Cks7v<OA~e@;E`P}<H04)@GW$Mmggsy^F8m0(JwaTb{$#3DB4ml4hM{(Ok;tu"
    "immA<LgXYuMTpMR|3TXLuBg7GWp~@wr4=Xy;%<kjUjHoqB&Pz`5Nv(~t6!D0?*%G<z#FvbG`*sFgdFg{vsv)Ca3Mhn(Uj4|gcr!J"
    "H2~F~jIOnYcD81IT{q`$MZ9YV7$Dx`lmi@{6?Cz0!*hnQ3;NiB`0Xjm_!*639w(tn*)<!|M*V47i`yeAy00yhTOWMz?zB$$i8w15"
    "UOn?{M%XTbT>EP0M`D!DYod&TLEOEsr2JpB$+kr5u+yQ^>9(@ZWS~atD%~T_<6kM06E25$GSXMlS#D7A_4#-|Lju3Q$7keotUf<G"
    "fe#ADx8(MKR9G?Fl7BSLI)$N;2Bb^DQu;{Zv6T*ew|p!L*m!vdXMQtgOr~ozh)&R>=qHs461~cdn3|jj`BdJ<GeCusfB$v^OTNXE"
    "(z@gLazhHWS|3p6o_4&H%tnX09`~oXY<;E!I6z10_$)QmC(JG%g`p>Esp$mrp!97M926SM#&gD%LU*EM046pL`#J$msiaoegbiWa"
    "etW4%?=i0nfEGho^y{rHQ82;yv;Hg)>cHG9stD4J5VVRkw5J*4i)IEMj2J0P!l9k#ZBDC=pqy+a+3q@+th92!7eget-IlH*#wo59"
    "NEm(epq)7W-gA_e9=`bymFd9_>0u<2Fx>zE8ri5e40GgY00F1l1n}br$ZGiLvBYQl0ssI200dcD"
)

FACT = [math.factorial(i) for i in range(64)]
COMB = [[math.comb(n, m) for m in range(n + 1)] for n in range(48)]
sumprod = math.sumprod

# Fixed-point precision parameters (pure integer, zero floats!)
BITS_I0 = 272   # ~72.2 decimal digits for Laguerre I0
ONE_I0  = 1 << BITS_I0
BITS_K0 = 304   # ~81.9 decimal digits for monomial-(x,z) K0
ONE_K0  = 1 << BITS_K0
BITS_KT = 336   # ~91.5 decimal digits internal for ln & K_tilde
ONE_KT  = 1 << BITS_KT


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def ceil_rshift(a: int, sh: int) -> int:
    return -((-a) >> sh)


def iv_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def iv_scale_frac(x, f: Fraction):
    n, d = f.numerator, f.denominator
    if n >= 0:
        return ((x[0] * n) // d, ceil_div(x[1] * n, d))
    return ((x[1] * n) // d, ceil_div(x[0] * n, d))


# ============================================================
# Exact Fraction 3D Laguerre-basis operator (A + V) at lambda = 1
# ============================================================
def lag_add(A: dict, B: dict, sb: Fraction = Fraction(1)) -> dict:
    out = dict(A)
    for k, v in B.items():
        nv = out.get(k, Fraction(0)) + sb * v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def lag_scale(A: dict, sc: Fraction) -> dict:
    if sc == 0:
        return {}
    return {k: v * sc for k, v in A.items() if v != 0}


def lag_mul_coord(P: dict, var: int, rate: Fraction) -> dict:
    """Multiply by u_var = X_var / (2 * rate) via X L_n = -(n+1)L_{n+1} + (2n+1)L_n - n L_{n-1}."""
    inv = Fraction(1) / (2 * rate)
    out = {}
    for (i, j, k), v in P.items():
        if v == 0:
            continue
        vi = v * inv
        n = i if var == 0 else (j if var == 1 else k)
        out[(i, j, k)] = out.get((i, j, k), Fraction(0)) + (2 * n + 1) * vi
        kp = (i + 1, j, k) if var == 0 else ((i, j + 1, k) if var == 1 else (i, j, k + 1))
        out[kp] = out.get(kp, Fraction(0)) - (n + 1) * vi
        if n > 0:
            km = (i - 1, j, k) if var == 0 else ((i, j - 1, k) if var == 1 else (i, j, k - 1))
            out[km] = out.get(km, Fraction(0)) - n * vi
    return {k: v for k, v in out.items() if v != 0}


def lag_deriv_u(P: dict, var: int, rate: Fraction) -> dict:
    """Apply d/du_var on P(X,Y,Z) e^{-(X+Y+Z)/2}: rate*(2 d/dX - 1) L_n = rate*(-L_n - 2 sum_{m<n} L_m)."""
    out = {}
    for (i, j, k), v in P.items():
        if v == 0:
            continue
        vr = v * rate
        out[(i, j, k)] = out.get((i, j, k), Fraction(0)) - vr
        v2 = -2 * vr
        if var == 0:
            for m in range(i):
                out[(m, j, k)] = out.get((m, j, k), Fraction(0)) + v2
        elif var == 1:
            for m in range(j):
                out[(i, m, k)] = out.get((i, m, k), Fraction(0)) + v2
        else:
            for m in range(k):
                out[(i, j, m)] = out.get((i, j, m), Fraction(0)) + v2
    return {k: v for k, v in out.items() if v != 0}


def apply_M_ops_lag_exact(P: dict, a: Fraction, b: Fraction, c: Fraction, lam: Fraction = Fraction(1)):
    """Exact Fraction (M1, M2, M0) in block Laguerre basis: (u1+u2)(A+lam V)psi = M1/(u1+u3) + M2/(u2+u3) + M0."""
    P1 = lag_deriv_u(P, 0, a)
    P2 = lag_deriv_u(P, 1, b)
    P3 = lag_deriv_u(P, 2, c)

    u1P1 = lag_mul_coord(P1, 0, a)
    f1 = lag_add(lag_add(lag_mul_coord(u1P1, 0, a), lag_mul_coord(u1P1, 1, b)), lag_mul_coord(u1P1, 2, c))
    t1 = lag_deriv_u(f1, 0, a)
    g23 = lag_mul_coord(lag_mul_coord(lag_add(P3, P2, Fraction(-1)), 1, b), 2, c)
    t2 = lag_add(lag_deriv_u(g23, 1, b), lag_deriv_u(g23, 2, c), Fraction(-1))
    u12P = lag_add(lag_mul_coord(P, 0, a), lag_mul_coord(P, 1, b))
    M1 = lag_add(lag_add(lag_scale(t1, Fraction(-2)), t2, Fraction(2)), u12P, Fraction(-2))

    u2P2 = lag_mul_coord(P2, 1, b)
    f2 = lag_add(lag_add(lag_mul_coord(u2P2, 0, a), lag_mul_coord(u2P2, 1, b)), lag_mul_coord(u2P2, 2, c))
    s1 = lag_deriv_u(f2, 1, b)
    g13 = lag_mul_coord(lag_mul_coord(lag_add(P3, P1, Fraction(-1)), 0, a), 2, c)
    s2 = lag_add(lag_deriv_u(g13, 0, a), lag_deriv_u(g13, 2, c), Fraction(-1))
    M2 = lag_add(lag_add(lag_scale(s1, Fraction(-2)), s2, Fraction(2)), u12P, Fraction(-2))

    M0 = lag_add(lag_scale(u12P, Fraction(1, 2)), P, 2 * lam)
    return M1, M2, M0


def lag_to_mixed_xz_exact(P: dict, D: int):
    """Exact Fraction conversion from L_i(X)L_j(Y)L_k(Z) to mixed X^p L_j(Y) Z^r."""
    L1 = [[Fraction((-1) ** p * COMB[n][p], FACT[p]) for p in range(n + 1)] for n in range(D + 1)]
    tmp = {}
    for (i, j, k), v in P.items():
        for r, lr in enumerate(L1[k]):
            key = (i, j, r)
            tmp[key] = tmp.get(key, Fraction(0)) + v * lr
    out = {}
    for (i, j, r), v in tmp.items():
        if v == 0:
            continue
        for p, lp in enumerate(L1[i]):
            key = (j, p, r)
            out[key] = out.get(key, Fraction(0)) + v * lp
    return {k: v for k, v in out.items() if v != 0}


# ============================================================
# Outward-rounded 304-bit -> 272-bit dimensionless K_tilde(p, r; A, C)
# ============================================================
def ivkt_from_frac(f: Fraction):
    q, r = divmod(f.numerator << BITS_KT, f.denominator)
    return (q, q) if r == 0 else (q, q + 1)


def ivkt_mul(a, b):
    p00, p01, p10, p11 = a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]
    return (min(p00, p01, p10, p11) >> BITS_KT, ceil_rshift(max(p00, p01, p10, p11), BITS_KT))


def ivkt_scale_frac(a, f: Fraction):
    num, den = f.numerator, f.denominator
    if num >= 0:
        return ((a[0] * num) // den, ceil_div(a[1] * num, den))
    return ((a[1] * num) // den, ceil_div(a[0] * num, den))


_LN2_KT = None


def _get_ln2_kt():
    global _LN2_KT
    if _LN2_KT is None:
        K = 136
        lo_s = hi_s = 0
        p3 = 3
        for k in range(K):
            d = (2 * k + 1) * p3
            q, rem = divmod(2 * ONE_KT, d)
            lo_s += q
            hi_s += q if rem == 0 else q + 1
            p3 *= 9
        tail = (ONE_KT // (3 ** (2 * K))) + 1
        _LN2_KT = (lo_s, hi_s + tail)
    return _LN2_KT


def ivkt_ln_ratio(A: Fraction, C: Fraction):
    assert A >= C > 0
    if A == C:
        return (0, 0)
    r = A / C
    e = r.numerator.bit_length() - r.denominator.bit_length()
    if (r < Fraction(1 << e, 1)) if e >= 0 else (r < Fraction(1, 1 << (-e))):
        e -= 1
    m = (r / Fraction(1 << e, 1)) if e >= 0 else (r * Fraction(1 << (-e), 1))
    if m > Fraction(4, 3):
        m /= 2
        e += 1
    t = (m - 1) / (m + 1)
    t_iv = ivkt_from_frac(t)
    t2_iv = ivkt_mul(t_iv, t_iv)
    term = t_iv
    acc = t_iv
    K = 90
    for k in range(1, K):
        term = ivkt_mul(term, t2_iv)
        d = 2 * k + 1
        acc = (acc[0] + term[0] // d, acc[1] + ceil_div(term[1], d))
    tail = (ONE_KT // (5 ** (2 * K + 1))) + 1
    ln_m = (2 * (acc[0] - tail), 2 * (acc[1] + tail))
    if e == 0:
        return ln_m
    ln2 = _get_ln2_kt()
    return (ln_m[0] + e * ln2[0], ln_m[1] + e * ln2[1]) if e > 0 else (ln_m[0] + e * ln2[1], ln_m[1] + e * ln2[0])


def build_K_table_dimless(Pmax: int, A: Fraction, C: Fraction):
    """Dimensionless K_tilde(p, r; A, C) = max(A,C) * A^p * C^r * K(p, r; A, C) at scale 2^BITS_K0."""
    swapped = C > A
    Ah, Ch = (C, A) if swapped else (A, C)
    q = (Ah - Ch) / Ah
    sh = BITS_KT - BITS_K0
    K_mid = [[0] * (Pmax + 1) for _ in range(Pmax + 1)]
    K_rad = [[0] * (Pmax + 1) for _ in range(Pmax + 1)]
    if q <= Fraction(13, 20):
        q_iv = ivkt_from_frac(q)
        q_tail_fac = q / (1 - q)
        qp = [(ONE_KT, ONE_KT)]
        for _ in range(560):
            nxt = ivkt_mul(qp[-1], q_iv)
            qp.append(nxt)
            if nxt[1] <= 1:
                break
        M_last = len(qp) - 1
        tail_q_hi = ivkt_scale_frac(qp[M_last], q_tail_fac)[1]
        Kt = [[None] * (Pmax + 1) for _ in range(Pmax + 1)]
        for p in range(Pmax + 1):
            lo_s = hi_s = 0
            for m, qm in enumerate(qp):
                d = p + m + 1
                lo_s += qm[0] // d
                hi_s += ceil_div(qm[1], d)
            hi_s += ceil_div(tail_q_hi, p + M_last + 2)
            fp = FACT[p]
            Kt[p][0] = (lo_s * fp, hi_s * fp)
        c_over_a = Ch / Ah
        for r in range(1, Pmax + 1):
            fr1 = FACT[r - 1]
            for p in range(Pmax - r + 1):
                sub = ivkt_scale_frac(Kt[p + 1][r - 1], c_over_a)
                rhs = FACT[p] * fr1 * ONE_KT
                Kt[p][r] = (rhs - sub[1], rhs - sub[0])
        for p0 in range(Pmax + 1):
            for r0 in range(Pmax - p0 + 1):
                iv = Kt[r0][p0] if swapped else Kt[p0][r0]
                lo = iv[0] >> sh
                hi = ceil_rshift(iv[1], sh)
                mid = (lo + hi) >> 1
                K_mid[p0][r0] = mid
                K_rad[p0][r0] = max(mid - lo, hi - mid)
    else:
        t0 = Ch / (Ah - Ch)
        Ik = [None] * (Pmax + 1)
        Ik[0] = ivkt_ln_ratio(Ah, Ch)
        for k in range(1, Pmax + 1):
            ik_prev = ivkt_scale_frac(Ik[k - 1], t0)
            inv_k = ivkt_from_frac(Fraction(1, k))
            Ik[k] = (inv_k[0] - ik_prev[1], inv_k[1] - ik_prev[0])
        Ah_over_diff = Ah / (Ah - Ch)
        for p0 in range(Pmax + 1):
            for r0 in range(Pmax - p0 + 1):
                p, r = (r0, p0) if swapped else (p0, r0)
                lo_v = hi_v = 0
                for j in range(p + 1):
                    binom = COMB[p][j]
                    ik = Ik[r + j]
                    if j & 1:
                        lo_v -= ik[1] * binom
                        hi_v -= ik[0] * binom
                    else:
                        lo_v += ik[0] * binom
                        hi_v += ik[1] * binom
                res = ivkt_scale_frac((lo_v, hi_v), Fraction(FACT[p + r], 1) * Ah_over_diff)
                lo = res[0] >> sh
                hi = ceil_rshift(res[1], sh)
                mid = (lo + hi) >> 1
                K_mid[p0][r0] = mid
                K_rad[p0][r0] = max(mid - lo, hi - mid)
    return K_mid, K_rad


# ============================================================
# Rigorous Fixed-Point Laguerre Rescaling T(r) & 3D Transform
# ============================================================
def make_T_rigorous(D: int, r: Fraction, BITS: int):
    ONE = 1 << BITS

    def iv_f(f: Fraction):
        q, rem = divmod(f.numerator << BITS, f.denominator)
        return (q, q) if rem == 0 else (q, q + 1)

    def iv_m(a, b):
        p00, p01, p10, p11 = a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]
        return (min(p00, p01, p10, p11) >> BITS, ceil_rshift(max(p00, p01, p10, p11), BITS))

    r_iv = iv_f(r)
    o_iv = iv_f(Fraction(1) - r)
    rp = [(ONE, ONE)] * (D + 1)
    op = [(ONE, ONE)] * (D + 1)
    for k in range(1, D + 1):
        rp[k] = iv_m(rp[k - 1], r_iv)
        op[k] = iv_m(op[k - 1], o_iv)
    T_col = []
    max_col_abs = 0
    max_col_rad = 0
    for m in range(D + 1):
        col = []
        s_abs = 0
        s_rad = 0
        rpm = rp[m]
        for n in range(m, D + 1):
            c = COMB[n][m]
            prod = iv_m(rpm, op[n - m])
            lo, hi = prod[0] * c, prod[1] * c
            mid = (lo + hi) >> 1
            rad = max(mid - lo, hi - mid)
            col.append(mid)
            s_abs += abs(mid) + rad
            s_rad += rad
        T_col.append(col)
        if s_abs > max_col_abs:
            max_col_abs = s_abs
        if s_rad > max_col_rad:
            max_col_rad = s_rad
    norm_hi = ceil_rshift(max_col_abs, BITS)
    T_sl = [[T_col[m][:L] for L in range(D - m + 2)] for m in range(D + 1)]
    return T_sl, norm_hi, max_col_rad


def frac_poly_to_lag_arr(P: dict, D: int, BITS: int):
    arr = [[[0] * (D - i - j + 1) for j in range(D - i + 1)] for i in range(D + 1)]
    max_abs = 0
    for (i, j, k), v in P.items():
        if v == 0:
            continue
        q, rem = divmod(v.numerator << BITS, v.denominator)
        mid = q + (1 if 2 * rem >= v.denominator else 0)
        arr[i][j][k] = mid
        av = abs(mid)
        if av > max_abs:
            max_abs = av
    return arr, 1, max_abs


def transform_3d_lag_rigorous(P_arr, D: int, R_P: int, M_P: int, Tx_t, Ty_t, Tz_t, BITS: int):
    Tx_sl, nx, dx = Tx_t
    Ty_sl, ny, dy = Ty_t
    Tz_sl, nz, dz = Tz_t
    R1 = 1 + ceil_rshift(M_P * dz, BITS) + R_P * nz
    M1 = 0
    A = []
    for i in range(D + 1):
        rem_i = D - i
        Pi = P_arr[i]
        tmp = []
        for j in range(rem_i + 1):
            Pij = Pi[j]
            lim = rem_i - j
            row = [sumprod(Pij[m3:], Tz_sl[m3][lim - m3 + 1]) >> BITS for m3 in range(lim + 1)]
            mx = max(max(row), -min(row))
            if mx > M1:
                M1 = mx
            tmp.append(row)
        B_i = []
        for m3 in range(rem_i + 1):
            lim = rem_i - m3
            col = [tmp[j][m3] for j in range(lim + 1)]
            B_i.append([sumprod(col[m2:], Ty_sl[m2][lim - m2 + 1]) >> BITS for m2 in range(lim + 1)])
        A.append(B_i)
    R2 = 1 + ceil_rshift(M1 * dy, BITS) + R1 * ny
    M2 = 0
    for B_i in A:
        for row in B_i:
            mx = max(max(row), -min(row))
            if mx > M2:
                M2 = mx
    R3 = 1 + ceil_rshift(M2 * dx, BITS) + R2 * nx
    out = []
    for m3 in range(D + 1):
        plane = []
        for m2 in range(D - m3 + 1):
            lim = D - m2 - m3
            col = [A[i][m3][m2] for i in range(lim + 1)]
            plane.append([sumprod(col[m1:], Tx_sl[m1][lim - m1 + 1]) >> BITS for m1 in range(lim + 1)])
        out.append(plane)
    return out, R3


def lag_identity_3d(P_arr, D: int):
    return [[[P_arr[i][j][k] for i in range(D - j - k + 1)] for j in range(D - k + 1)] for k in range(D + 1)]


def lag_mul_xyz_rigorous(U, D: int, R_U: int, ax: Fraction, ay: Fraction, az: Fraction, BITS: int):
    def f_to_mr(f: Fraction):
        if f == 0:
            return 0, 0
        q, rem = divmod(f.numerator << BITS, f.denominator)
        return (q, 0) if rem == 0 else (q + (1 if 2 * rem >= f.denominator else 0), 1)

    axm, axr = f_to_mr(ax)
    aym, ayr = f_to_mr(ay)
    azm, azr = f_to_mr(az)
    Dn = D + 1
    V = [[[0] * (Dn - m3 - m2 + 1) for m2 in range(Dn - m3 + 1)] for m3 in range(Dn + 1)]
    max_U = 0
    for m3 in range(D + 1):
        Um3 = U[m3]
        for m2 in range(D - m3 + 1):
            Um32 = Um3[m2]
            for m1, v in enumerate(Um32):
                if v == 0:
                    continue
                av = abs(v)
                if av > max_U:
                    max_U = av
                if axm != 0:
                    vx = (v * axm) >> BITS
                    V[m3][m2][m1] += (2 * m1 + 1) * vx
                    V[m3][m2][m1 + 1] -= (m1 + 1) * vx
                    if m1 > 0:
                        V[m3][m2][m1 - 1] -= m1 * vx
                if aym != 0:
                    vy = (v * aym) >> BITS
                    V[m3][m2][m1] += (2 * m2 + 1) * vy
                    V[m3][m2 + 1][m1] -= (m2 + 1) * vy
                    if m2 > 0:
                        V[m3][m2 - 1][m1] -= m2 * vy
                if azm != 0:
                    vz = (v * azm) >> BITS
                    V[m3][m2][m1] += (2 * m3 + 1) * vz
                    V[m3 + 1][m2][m1] -= (m3 + 1) * vz
                    if m3 > 0:
                        V[m3 - 1][m2][m1] -= m3 * vz
    W_max = 4 * Dn + 1

    def term_err(am, ar):
        if am == 0 and ar == 0:
            return 0
        return W_max * (1 + ceil_rshift(max_U * ar + R_U * (abs(am) + ar), BITS))

    R_V = term_err(axm, axr) + term_err(aym, ayr) + term_err(azm, azr)
    return V, R_V


def lag_dot_rigorous(U, DU: int, R_U: int, V, DV: int, R_V: int, BITS: int):
    Dm = min(DU, DV)
    mid_2b = 0
    sum_abs_U = 0
    sum_abs_V = 0
    cnt = 0
    for m3 in range(Dm + 1):
        Um3, Vm3 = U[m3], V[m3]
        for m2 in range(Dm - m3 + 1):
            lim = Dm - m3 - m2 + 1
            u_row = Um3[m2][:lim]
            v_row = Vm3[m2][:lim]
            mid_2b += sumprod(u_row, v_row)
            sum_abs_U += sum(abs(x) for x in u_row)
            sum_abs_V += sum(abs(x) for x in v_row)
            cnt += lim
    rad_2b = R_V * sum_abs_U + R_U * sum_abs_V + cnt * R_U * R_V
    return ((mid_2b - rad_2b) >> BITS, ceil_rshift(mid_2b + rad_2b, BITS))


# ============================================================
# Part B: Laguerre-y + Summed Exact Signed 2D Kronecker K0
# ============================================================
def eval_K0_pair_rigorous(M1_mix_1, D1: int, a1: Fraction, b1: Fraction, c1: Fraction,
                          M1_mix_2, D2: int, a2: Fraction, b2: Fraction, c2: Fraction,
                          K_mid, K_rad, same_block: bool = False):
    BITS = BITS_K0
    ONE = ONE_K0
    A, B, C = a1 + a2, b1 + b2, c1 + c2
    rx1, ry1, rz1 = 2 * a1 / A, 2 * b1 / B, 2 * c1 / C
    rx2, ry2, rz2 = 2 * a2 / A, 2 * b2 / B, 2 * c2 / C

    def rescale_xz_and_Ty(M_mix, D, rx, ry, rz):
        if rx == Fraction(1) and ry == Fraction(1) and rz == Fraction(1):
            slices = [{} for _ in range(D + 1)]
            for j in range(D + 1):
                Mj = M_mix[j]
                for p in range(D - j + 1):
                    Mjp = Mj[p]
                    for r, v in enumerate(Mjp):
                        if v != 0:
                            slices[j][(p, r)] = v
            return slices, 1

        def iv_f(f: Fraction):
            q, rem = divmod(f.numerator << BITS, f.denominator)
            return (q, q) if rem == 0 else (q, q + 1)

        def iv_m(u, v):
            p00, p01, p10, p11 = u[0] * v[0], u[0] * v[1], u[1] * v[0], u[1] * v[1]
            return (min(p00, p01, p10, p11) >> BITS, ceil_rshift(max(p00, p01, p10, p11), BITS))

        rx_iv, rz_iv = iv_f(rx), iv_f(rz)
        rxp = [(ONE, ONE)] * (D + 1)
        rzp = [(ONE, ONE)] * (D + 1)
        for k in range(1, D + 1):
            rxp[k] = iv_m(rxp[k - 1], rx_iv)
            rzp[k] = iv_m(rzp[k - 1], rz_iv)
        tmp = {}
        max_tmp = 0
        max_R1 = 1
        for p in range(D + 1):
            for r in range(D - p + 1):
                fac_iv = iv_m(rxp[p], rzp[r])
                f_mid = (fac_iv[0] + fac_iv[1]) >> 1
                f_rad = max(f_mid - fac_iv[0], fac_iv[1] - f_mid)
                f_abs = abs(f_mid) + f_rad
                lim_j = D - p - r
                col = []
                for j in range(lim_j + 1):
                    v = M_mix[j][p][r]
                    mv = (v * f_mid) >> BITS
                    col.append(mv)
                    av = abs(mv)
                    if av > max_tmp:
                        max_tmp = av
                    err = 1 + ceil_rshift(abs(v) * f_rad + f_abs, BITS)
                    if err > max_R1:
                        max_R1 = err
                tmp[(p, r)] = col
        if ry == Fraction(1):
            slices = [{} for _ in range(D + 1)]
            for (p, r), col in tmp.items():
                for m2, v in enumerate(col):
                    if v != 0:
                        slices[m2][(p, r)] = v
            return slices, max_R1
        Ty_sl, ny, dy = make_T_rigorous(D, ry, BITS)
        R_out = 1 + ceil_rshift(max_tmp * dy, BITS) + max_R1 * ny
        slices = [{} for _ in range(D + 1)]
        for (p, r), col in tmp.items():
            lim_j = D - p - r
            for m2 in range(lim_j + 1):
                v = sumprod(col[m2:], Ty_sl[m2][lim_j - m2 + 1]) >> BITS
                if v != 0:
                    slices[m2][(p, r)] = v
        return slices, R_out

    A_sl, R_A = rescale_xz_and_Ty(M1_mix_1, D1, rx1, ry1, rz1)
    if same_block:
        B_sl, R_B0 = A_sl, R_A
    else:
        B_sl, R_B0 = rescale_xz_and_Ty(M1_mix_2, D2, rx2, ry2, rz2)

    m_BC = min(B, C)
    sB = m_BC / B
    sC = m_BC / C
    qB, remB = divmod(sB.numerator << BITS, sB.denominator)
    sBm = qB + (1 if 2 * remB >= sB.denominator else 0)
    sBr = 0 if remB == 0 else 1
    qC, remC = divmod(sC.numerator << BITS, sC.denominator)
    sCm = qC + (1 if 2 * remC >= sC.denominator else 0)
    sCr = 0 if remC == 0 else 1

    M2_max = min(D1, D2 + 1)
    Bhat = [{} for _ in range(M2_max + 1)]
    max_B0 = 0
    for sl in B_sl:
        for v in sl.values():
            av = abs(v)
            if av > max_B0:
                max_B0 = av

    for m2 in range(M2_max + 1):
        d = {}
        if m2 <= D2:
            c0 = 2 * m2 + 1
            for (p, r), v in B_sl[m2].items():
                d[(p, r)] = d.get((p, r), 0) + c0 * ((v * sBm) >> BITS)
                d[(p, r + 1)] = d.get((p, r + 1), 0) + ((v * sCm) >> BITS)
        if m2 + 1 <= D2:
            c1 = -(m2 + 1)
            for (p, r), v in B_sl[m2 + 1].items():
                d[(p, r)] = d.get((p, r), 0) + c1 * ((v * sBm) >> BITS)
        if m2 > 0 and m2 - 1 <= D2:
            c2 = -m2
            for (p, r), v in B_sl[m2 - 1].items():
                d[(p, r)] = d.get((p, r), 0) + c2 * ((v * sBm) >> BITS)
        Bhat[m2] = {k: v for k, v in d.items() if v != 0}

    W_B = 4 * (D2 + 1) + 1
    R_B = W_B * (1 + ceil_rshift(max_B0 * sBr + R_B0 * (abs(sBm) + sBr), BITS)) + (
        1 + ceil_rshift(max_B0 * sCr + R_B0 * (abs(sCm) + sCr), BITS)
    )

    D_tot = D1 + D2 + 1
    C_mid = {}
    for m2 in range(M2_max + 1):
        Am = A_sl[m2]
        Bm = Bhat[m2]
        if not Am or not Bm:
            continue
        maxA = max(abs(v) for v in Am.values())
        maxB = max(abs(v) for v in Bm.values())
        if maxA == 0 or maxB == 0:
            continue
        d1m = D1 - m2
        d2m = D2 + 1 - m2
        dm = d1m + d2m
        cols = dm + 1
        W = (maxA * maxB * min(len(Am), len(Bm))).bit_length() + 2
        row_shift = cols * W
        rowsA = {}
        for (p, r), v in Am.items():
            rowsA[p] = rowsA.get(p, 0) + (v << (r * W))
        pA = 0
        for p, rv in rowsA.items():
            pA += rv << (p * row_shift)
        rowsB = {}
        for (p, r), v in Bm.items():
            rowsB[p] = rowsB.get(p, 0) + (v << (r * W))
        pB = 0
        for p, rv in rowsB.items():
            pB += rv << (p * row_shift)
        rem = pA * pB
        mask = (1 << W) - 1
        half = 1 << (W - 1)
        base = 1 << W
        row_mask = (1 << row_shift) - 1
        for p in range(dm + 1):
            if rem == 0:
                break
            low = rem & row_mask
            rem >>= row_shift
            n_r = dm - p + 1
            for r in range(n_r):
                v = low & mask
                if v >= half:
                    v -= base
                if v != 0:
                    C_mid[(p, r)] = C_mid.get((p, r), 0) + v
                low = (low - v) >> W
            if low != 0:
                assert low == (1 << (p * W)), "Kronecker row carry mismatch"
                rem += 1
        assert rem == 0, "Kronecker carry overflow"

    dot_mid_3b = 0
    dot_krad_3b = 0
    for (p, r), cv in C_mid.items():
        dot_mid_3b += cv * K_mid[p][r]
        dot_krad_3b += abs(cv) * K_rad[p][r]

    K_max_deg = [0] * (D_tot + 1)
    for p in range(D_tot + 1):
        for r in range(D_tot - p + 1):
            kh = K_mid[p][r] + K_rad[p][r]
            if kh > K_max_deg[p + r]:
                K_max_deg[p + r] = kh
    a_deg = [0] * (D1 + 1)
    b_deg = [0] * (D2 + 2)
    for m2 in range(M2_max + 1):
        for (p, r), v in A_sl[m2].items():
            a_deg[p + r] += abs(v)
        for (p, r), v in Bhat[m2].items():
            b_deg[p + r] += abs(v)
    err_3b = dot_krad_3b
    for d1 in range(D1 + 1):
        ad1 = a_deg[d1]
        for d2 in range(D2 + 2):
            km = K_max_deg[d1 + d2]
            c_err_2b = (
                R_B * ad1 * (d2 + 1)
                + R_A * b_deg[d2] * (d1 + 1)
                + R_A * R_B * (M2_max + 1) * (d1 + 1) * (d2 + 1)
            )
            err_3b += km * c_err_2b

    lo_b = (dot_mid_3b - err_3b) >> (2 * BITS)
    hi_b = ceil_rshift(dot_mid_3b + err_3b, 2 * BITS)
    scale = Fraction(1) / (m_BC * B * max(A, C))
    return ((lo_b * scale.numerator) // scale.denominator, ceil_div(hi_b * scale.numerator, scale.denominator))


# ============================================================
# Built-in exact-Fraction mathematical self-tests
# ============================================================
def run_self_tests():
    # 1. Exact 6D (r1, r2, r12) Laplacian check of apply_M_ops_lag_exact at rational point
    a, b, c, lam = Fraction(3, 10), Fraction(7, 10), Fraction(9, 10), Fraction(1, 1)
    P_lag = {(2, 1, 0): Fraction(2), (1, 0, 2): Fraction(-3), (0, 0, 0): Fraction(5)}
    M1_l, M2_l, M0_l = apply_M_ops_lag_exact(P_lag, a, b, c, lam)
    u1, u2, u3 = Fraction(1, 2), Fraction(2, 3), Fraction(5, 4)
    X, Y, Z = 2 * a * u1, 2 * b * u2, 2 * c * u3

    def eval_lag(D_lag):
        def eval_L(n, x):
            return sum(Fraction((-1) ** p * COMB[n][p], FACT[p]) * (x ** p) for p in range(n + 1))
        return sum(v * eval_L(i, X) * eval_L(j, Y) * eval_L(k, Z) for (i, j, k), v in D_lag.items())

    lhs = eval_lag(M1_l) / (u1 + u3) + eval_lag(M2_l) / (u2 + u3) + eval_lag(M0_l)
    P1 = lag_deriv_u(P_lag, 0, a)
    P2 = lag_deriv_u(P_lag, 1, b)
    P3 = lag_deriv_u(P_lag, 2, c)
    f0 = eval_lag(P_lag)
    f1, f2, f3 = eval_lag(P1), eval_lag(P2), eval_lag(P3)
    f11 = eval_lag(lag_deriv_u(P1, 0, a))
    f22 = eval_lag(lag_deriv_u(P2, 1, b))
    f33 = eval_lag(lag_deriv_u(P3, 2, c))
    f12 = eval_lag(lag_deriv_u(P1, 1, b))
    f13 = eval_lag(lag_deriv_u(P1, 2, c))
    f23 = eval_lag(lag_deriv_u(P2, 2, c))
    gr1, gr2, gr12 = -f1 + f2 + f3, f1 - f2 + f3, f1 + f2 - f3
    gr1r1 = f11 + f22 + f33 - 2 * f12 - 2 * f13 + 2 * f23
    gr2r2 = f11 + f22 + f33 - 2 * f12 + 2 * f13 - 2 * f23
    gr12r12 = f11 + f22 + f33 + 2 * f12 - 2 * f13 - 2 * f23
    gr1r12 = -f11 + f22 - f33 + 2 * f13
    gr2r12 = f11 - f22 - f33 + 2 * f23
    r1, r2, r12 = (u2 + u3) / 2, (u1 + u3) / 2, (u1 + u2) / 2
    cos1 = (r1 * r1 + r12 * r12 - r2 * r2) / (2 * r1 * r12)
    cos2 = (r2 * r2 + r12 * r12 - r1 * r1) / (2 * r2 * r12)
    D1_op = gr1r1 + (2 / r1) * gr1 + gr12r12 + (2 / r12) * gr12 + 2 * cos1 * gr1r12
    D2_op = gr2r2 + (2 / r2) * gr2 + gr12r12 + (2 / r12) * gr12 + 2 * cos2 * gr2r12
    rhs = (u1 + u2) * (-Fraction(1, 2) * (D1_op + D2_op) + (-1 / r1 - 1 / r2 + Fraction(1, 2) + lam / r12) * f0)
    assert lhs == rhs, "6D Laplacian self-test failed"

    # 2. Exact Euler homogeneity identity for K_tilde across both q <= 0.65 and q > 0.65
    for A_t, C_t in [(Fraction(10), Fraction(7)), (Fraction(100), Fraction(1)), (Fraction(3, 10000), Fraction(500))]:
        Km, Kr = build_K_table_dimless(10, A_t, C_t)
        M_t = max(A_t, C_t)
        for p, r in [(0, 0), (4, 3), (5, 4)]:
            k1 = (Km[p + 1][r] - Kr[p + 1][r], Km[p + 1][r] + Kr[p + 1][r])
            k2 = (Km[p][r + 1] - Kr[p][r + 1], Km[p][r + 1] + Kr[p][r + 1])
            tot = iv_add(iv_scale_frac(k1, C_t / M_t), iv_scale_frac(k2, A_t / M_t))
            exact_rhs = FACT[p] * FACT[r] * ONE_K0
            assert tot[0] <= exact_rhs <= tot[1], "K_tilde Euler identity failed"


def main():
    run_self_tests()

    trans = lzma.decompress(base64.b85decode(COEFFS_B85.encode("ascii")))
    assert len(trans) == N_COEFFS * NBYTES, "Coefficient payload length mismatch"
    coeffs = [
        int.from_bytes(bytes(trans[b * N_COEFFS + idx] for b in range(NBYTES)), "big", signed=True)
        for idx in range(N_COEFFS)
    ]

    # Build exact symmetric blocks from sectors and Laguerre coefficients
    basis_pos = 0
    blocks = []
    for an, bn, cn, om, sym_ab in SECTORS:
        assert an > 0 and bn > 0 and cn > 0, "Exponents must be strictly positive"
        a, b, c = Fraction(an, 20000), Fraction(bn, 20000), Fraction(cn, 20000)
        P_sec = {}
        for i in range(om + 1):
            for j in range(om - i + 1):
                if sym_ab and i > j:
                    continue
                for k in range(om - i - j + 1):
                    cv = coeffs[basis_pos]
                    basis_pos += 1
                    if cv != 0:
                        P_sec[(i, j, k)] = Fraction(cv, 1 << SHIFT_C)
        if sym_ab:
            assert an == bn, "Symmetric sector must have a == b"
            P_sym = {}
            for (i, j, k), v in P_sec.items():
                P_sym[(i, j, k)] = P_sym.get((i, j, k), Fraction(0)) + v
                P_sym[(j, i, k)] = P_sym.get((j, i, k), Fraction(0)) + v
            P_sym = {k: v for k, v in P_sym.items() if v != 0}
            blocks.append((a, b, c, om, P_sym, len(blocks)))
        else:
            P_ex = {(j, i, k): v for (i, j, k), v in P_sec.items()}
            idx = len(blocks)
            blocks.append((a, b, c, om, P_sec, idx + 1))
            blocks.append((b, a, c, om, P_ex, idx))
    assert basis_pos == N_COEFFS, "Basis coefficient count mismatch"
    NB = len(blocks)

    # Exact Fraction operator action (A + V) psi_b -> (M1, M2, M0) per block
    bdata = []
    for a, b, c, D, P_lag, dual in blocks:
        M1_l, M2_l, M0_l = apply_M_ops_lag_exact(P_lag, a, b, c, Fraction(1))
        P_arr = frac_poly_to_lag_arr(P_lag, D, BITS_I0)
        M1_arr = frac_poly_to_lag_arr(M1_l, D + 2, BITS_I0)
        M2_arr = frac_poly_to_lag_arr(M2_l, D + 2, BITS_I0)
        M0_arr = frac_poly_to_lag_arr(M0_l, D + 1, BITS_I0)
        M1_mix_d = lag_to_mixed_xz_exact(M1_l, D + 2)
        DM1 = D + 2
        M1_mix = [[[0] * (DM1 - j - p + 1) for p in range(DM1 - j + 1)] for j in range(DM1 + 1)]
        for (j, p, r), v in M1_mix_d.items():
            q, rem = divmod(v.numerator << BITS_K0, v.denominator)
            M1_mix[j][p][r] = q + (1 if 2 * rem >= v.denominator else 0)
        bdata.append((a, b, c, D, dual, P_arr, M1_arr, M2_arr, M0_arr, M1_mix))

    # Part A: Dual-folded Laguerre orthonormal polynomial integrals (V_norm, <psi|A+V|psi>, R_poly)
    V_iv = (0, 0)
    AV_iv = (0, 0)
    Rpoly_iv = (0, 0)
    seen = set()
    for b1 in range(NB):
        for b2 in range(b1, NB):
            d1, d2 = bdata[b1][4], bdata[b2][4]
            key = (b1, b2)
            dkey = (min(d1, d2), max(d1, d2))
            if key in seen:
                continue
            seen.add(key)
            seen.add(dkey)
            w_dual = 1 if key == dkey else 2
            w_ord = 1 if b1 == b2 else 2
            a1, b1v, c1, D1 = bdata[b1][:4]
            a2, b2v, c2, D2 = bdata[b2][:4]
            A, B, C = a1 + a2, b1v + b2v, c1 + c2
            invABC = Fraction(1) / (A * B * C)
            if b1 == b2:
                P1 = (lag_identity_3d(bdata[b1][5][0], D1), bdata[b1][5][1])
                M1_1 = (lag_identity_3d(bdata[b1][6][0], D1 + 2), bdata[b1][6][1])
                M2_1 = (lag_identity_3d(bdata[b1][7][0], D1 + 2), bdata[b1][7][1])
                M0_1 = (lag_identity_3d(bdata[b1][8][0], D1 + 1), bdata[b1][8][1])
                P2, M1_2, M2_2, M0_2 = P1, M1_1, M2_1, M0_1
            else:
                Tx1 = make_T_rigorous(D1 + 2, 2 * a1 / A, BITS_I0)
                Ty1 = make_T_rigorous(D1 + 2, 2 * b1v / B, BITS_I0)
                Tz1 = make_T_rigorous(D1 + 2, 2 * c1 / C, BITS_I0)
                Tx2 = make_T_rigorous(D2 + 2, 2 * a2 / A, BITS_I0)
                Ty2 = make_T_rigorous(D2 + 2, 2 * b2v / B, BITS_I0)
                Tz2 = make_T_rigorous(D2 + 2, 2 * c2 / C, BITS_I0)
                P1 = transform_3d_lag_rigorous(bdata[b1][5][0], D1, bdata[b1][5][1], bdata[b1][5][2], Tx1, Ty1, Tz1, BITS_I0)
                M1_1 = transform_3d_lag_rigorous(bdata[b1][6][0], D1 + 2, bdata[b1][6][1], bdata[b1][6][2], Tx1, Ty1, Tz1, BITS_I0)
                M2_1 = transform_3d_lag_rigorous(bdata[b1][7][0], D1 + 2, bdata[b1][7][1], bdata[b1][7][2], Tx1, Ty1, Tz1, BITS_I0)
                M0_1 = transform_3d_lag_rigorous(bdata[b1][8][0], D1 + 1, bdata[b1][8][1], bdata[b1][8][2], Tx1, Ty1, Tz1, BITS_I0)
                P2 = transform_3d_lag_rigorous(bdata[b2][5][0], D2, bdata[b2][5][1], bdata[b2][5][2], Tx2, Ty2, Tz2, BITS_I0)
                M1_2 = transform_3d_lag_rigorous(bdata[b2][6][0], D2 + 2, bdata[b2][6][1], bdata[b2][6][2], Tx2, Ty2, Tz2, BITS_I0)
                M2_2 = transform_3d_lag_rigorous(bdata[b2][7][0], D2 + 2, bdata[b2][7][1], bdata[b2][7][2], Tx2, Ty2, Tz2, BITS_I0)
                M0_2 = transform_3d_lag_rigorous(bdata[b2][8][0], D2 + 1, bdata[b2][8][1], bdata[b2][8][2], Tx2, Ty2, Tz2, BITS_I0)

            mAC, mBC = min(A, C), min(B, C)
            sA_13, sC_13 = mAC / A, mAC / C
            sB_23, sC_23 = mBC / B, mBC / C
            P1_w13 = lag_mul_xyz_rigorous(P1[0], D1, P1[1], sA_13, Fraction(0), sC_13, BITS_I0)
            P1_w23 = lag_mul_xyz_rigorous(P1[0], D1, P1[1], Fraction(0), sB_23, sC_23, BITS_I0)
            M01_w13 = lag_mul_xyz_rigorous(M0_1[0], D1 + 1, M0_1[1], sA_13, Fraction(0), sC_13, BITS_I0)
            M01_w23 = lag_mul_xyz_rigorous(M0_1[0], D1 + 1, M0_1[1], Fraction(0), sB_23, sC_23, BITS_I0)
            if b1 == b2:
                P2_w13, P2_w23, M02_w13, M02_w23 = P1_w13, P1_w23, M01_w13, M01_w23
            else:
                P2_w13 = lag_mul_xyz_rigorous(P2[0], D2, P2[1], sA_13, Fraction(0), sC_13, BITS_I0)
                P2_w23 = lag_mul_xyz_rigorous(P2[0], D2, P2[1], Fraction(0), sB_23, sC_23, BITS_I0)
                M02_w13 = lag_mul_xyz_rigorous(M0_2[0], D2 + 1, M0_2[1], sA_13, Fraction(0), sC_13, BITS_I0)
                M02_w23 = lag_mul_xyz_rigorous(M0_2[0], D2 + 1, M0_2[1], Fraction(0), sB_23, sC_23, BITS_I0)

            v_dot = lag_dot_rigorous(P1_w13[0], D1 + 1, P1_w13[1], P2_w23[0], D2 + 1, P2_w23[1], BITS_I0)
            V_iv = iv_add(V_iv, iv_scale_frac(v_dot, Fraction(2 * w_dual * w_ord) * invABC / (mAC * mBC)))

            def av_dir(Pa_w23, Pa_w13, Da, M1b, M2b, M0b_w23, Db):
                t1 = iv_scale_frac(lag_dot_rigorous(Pa_w23[0], Da + 1, Pa_w23[1], M1b[0], Db + 2, M1b[1], BITS_I0), invABC / mBC)
                t2 = iv_scale_frac(lag_dot_rigorous(Pa_w13[0], Da + 1, Pa_w13[1], M2b[0], Db + 2, M2b[1], BITS_I0), invABC / mAC)
                t3 = iv_scale_frac(lag_dot_rigorous(Pa_w13[0], Da + 1, Pa_w13[1], M0b_w23[0], Db + 2, M0b_w23[1], BITS_I0), invABC / (mAC * mBC))
                return iv_add(iv_add(t1, t2), t3)

            av_c = av_dir(P1_w23, P1_w13, D1, M1_2, M2_2, M02_w23, D2)
            if b1 != b2:
                av_c = iv_add(av_c, av_dir(P2_w23, P2_w13, D2, M1_1, M2_1, M01_w23, D1))
            AV_iv = iv_add(AV_iv, iv_scale_frac(av_c, Fraction(w_dual)))

            def rp_dir(M1a, M0a_w23, M0a_w13, Da, M1b, M2b, Db):
                t1 = iv_scale_frac(lag_dot_rigorous(M1a[0], Da + 2, M1a[1], M2b[0], Db + 2, M2b[1], BITS_I0), invABC)
                t2 = iv_scale_frac(lag_dot_rigorous(M0a_w23[0], Da + 2, M0a_w23[1], M1b[0], Db + 2, M1b[1], BITS_I0), invABC / mBC)
                t3 = iv_scale_frac(lag_dot_rigorous(M0a_w13[0], Da + 2, M0a_w13[1], M2b[0], Db + 2, M2b[1], BITS_I0), invABC / mAC)
                return iv_add(iv_add(t1, t2), t3)

            rp_c = rp_dir(M1_1, M01_w23, M01_w13, D1, M1_2, M2_2, D2)
            if b1 != b2:
                rp_c = iv_add(rp_c, rp_dir(M1_2, M02_w23, M02_w13, D2, M1_1, M2_1, D1))
            t4 = iv_scale_frac(
                lag_dot_rigorous(M01_w13[0], D1 + 2, M01_w13[1], M02_w23[0], D2 + 2, M02_w23[1], BITS_I0),
                Fraction(w_ord, 2) * invABC / (mAC * mBC),
            )
            Rpoly_iv = iv_add(Rpoly_iv, iv_scale_frac(iv_add(rp_c, t4), Fraction(w_dual)))

    # Part B: All 406 unordered pairs for K0(M1_1, M1_2)
    K0_iv = (0, 0)
    K_cache = {}
    for b1 in range(NB):
        a1, b1v, c1, D1 = bdata[b1][:4]
        for b2 in range(b1, NB):
            a2, b2v, c2, D2 = bdata[b2][:4]
            w = 1 if b1 == b2 else 2
            A, C = a1 + a2, c1 + c2
            Pmax = D1 + D2 + 5
            ckey = (A, C)
            if ckey not in K_cache or len(K_cache[ckey][0]) <= Pmax:
                K_cache[ckey] = build_K_table_dimless(Pmax, A, C)
            K_mid, K_rad = K_cache[ckey]
            k_iv = eval_K0_pair_rigorous(
                bdata[b1][9], D1 + 2, a1, b1v, c1,
                bdata[b2][9], D2 + 2, a2, b2v, c2,
                K_mid, K_rad, same_block=(b1 == b2),
            )
            K0_iv = iv_add(K0_iv, (k_iv[0] * w, k_iv[1] * w))

    # Final exact Fraction certification of two-sided Z_c bounds!
    V_lo, V_hi = Fraction(V_iv[0], ONE_I0), Fraction(V_iv[1], ONE_I0)
    AV_lo, AV_hi = Fraction(AV_iv[0], ONE_I0), Fraction(AV_iv[1], ONE_I0)
    R_lo = Fraction(Rpoly_iv[0], ONE_I0) + Fraction(K0_iv[0], ONE_K0)
    R_hi = Fraction(Rpoly_iv[1], ONE_I0) + Fraction(K0_iv[1], ONE_K0)

    assert V_lo > 0, "V_norm lower bound must be positive"
    M1_lo, M1_hi = -AV_hi, -AV_lo
    assert M1_lo > 0, "M1 = -<psi|A+V|psi> lower bound must be positive"
    assert R_lo >= 0, "Weighted residual R_num lower bound must be nonnegative"

    lam_RR_lo = Fraction(1) + M1_lo / V_hi
    lam_LM_hi = Fraction(1) + R_hi / M1_lo
    assert lam_RR_lo > Fraction(1) and lam_LM_hi >= lam_RR_lo

    Z_lo_exact = Fraction(1) / lam_LM_hi
    Z_hi_exact = Fraction(1) / lam_RR_lo

    # Exact integer outward decimal formatting (30 decimal digits, zero floats!)
    DEC = 30
    SCALE10 = 10 ** DEC
    lo_int = (Z_lo_exact.numerator * SCALE10) // Z_lo_exact.denominator
    hi_int = ceil_div(Z_hi_exact.numerator * SCALE10, Z_hi_exact.denominator)
    assert 0 < lo_int < hi_int < SCALE10
    lo_str = f"0.{lo_int:0{DEC}d}"
    hi_str = f"0.{hi_int:0{DEC}d}"
    assert Fraction(lo_str) <= Z_lo_exact and Z_hi_exact <= Fraction(hi_str)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()

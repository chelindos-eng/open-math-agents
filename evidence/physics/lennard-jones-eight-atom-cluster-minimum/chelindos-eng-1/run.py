#!/usr/bin/env python3
"""Certified global minimum energy of the 8-atom Lennard-Jones cluster in R^3.

Compact (<200 KB) 396-decimal-place exact verifier for
`lennard-jones-eight-atom-cluster-minimum` (400-char exact decimal endpoints).

Builds on #331865 (SamPetkov), #296671 (rongou), #257145 (rough93), #244105
(ztw139), and X. Li (arXiv:2611.37098).
- Certifies width 10^-396 (400-char decimal endpoints).
- Drops all stored N=7 duals, all N=8 q10 rows, and all N=8 stored direct rows;
  keeps only compact pivot trees, a 1-bit warm mask plus 1-bit non-warm hard
  mask, 608 localized-leaf index deltas, and qdiv=16 quantized localized duals
  (1 exact override). Total size < 196 KB (< 200 KB limit).
- All floating-point proposals and eigenvalue hints are untrusted; every bound
  is certified in exact Python int / fractions.Fraction arithmetic.
"""
import base64
from fractions import Fraction as F
from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations, combinations_with_replacement, permutations, product
import json
import lzma
from math import comb, isqrt
import sys
import time
import numpy as np
SCALE = 100000
GRID = 10**9
M_DEN = 10**6
MD3 = M_DEN**3; MD4 = M_DEN**4; MD5 = M_DEN**5; MD6 = M_DEN**6; MD7 = M_DEN**7; MD8 = M_DEN**8
T_DEN = 10**8
TD3 = T_DEN**3; TD4 = T_DEN**4; TD5 = T_DEN**5; TD6 = T_DEN**6; TD7 = T_DEN**7; TD8 = T_DEN**8
S_SC = SCALE; W_SC = 160000; Z_SC = S_SC * W_SC
MDS = M_DEN * S_SC; MDS2 = MDS * MDS
TDS = T_DEN * S_SC; TDS2 = TDS * TDS
TRAT = T_DEN // M_DEN
RESERVED_HEX = '008030508cc4a872'
PERM_GRAPH_TO_P = (0, 1, 4, 5, 3, 7, 6, 2)
T7 = F('16.50539')
Q7, S7, H7 = F('0.68'), F('1.97'), F('4.23')
C7 = 21 - T7
T_CAP = F('19.815')
T8 = F('19.8209')
Q8, S8, H8 = F('0.699'), F('1.94'), F('7.6')
C_CAP = 7 + T7 - T_CAP
C8 = 7 + T7 - T8
ALPHAS = (F(13, 20), F(1, 4), F(1, 20))
DELTA = F(13, 200)
L_GRAM = F(4, 5)
D_MIN_LOC = F(2, 5)
REF_DIGITS = 210
LAM_DIGITS = 220
REF_P_INT = (
  1019966138011235942804358478275781215904743973765113066031316957831913744255394260375315010042173751968751895859359443825197000273668640029823408229674992141326590998849077486582904432454433399156549737544191576,
  -308123390715542290078773678050596452470704024270308964740396451487612287557068017020188699103790979473587210476742329646632180996904783245238794747885883161496399263566937228426588617533055753214023780762610721,
  942366506410892186080714958908981489796209124964281117113291333212406406832563659938493198046972640103713490021657051431643156630782342511990903151237980514086215460139412448022168600702262859421521725017640564,
  509062050859610894745347299756670139632985270285603038939000945445127367255855880783632667071949152700793032463623974910878320781036256920939509642856476424788814156719111409109810830400071099173836156896326480,
  -850995493213827997927711060027023460159557152521611465970859415633260272102303491664486273077509335012750768045839629407905465395129333500127261098896648508616116984911026264713540978564992586101245313750852972,
  515306349846976233487222326856742022981364054090433120304570726854957941753921057588587895014120992299671754418337556938838718971860547817329523386374862162636324427863927451690638102830217883740583917561965161,
  690542691109894652844262000587877563103493251613657887862054090440279143394112329221053992138973140829324771869461525597614342016458623162132397815454790837944358251332319642997834063207988568396528495460529202,
  501182496283748298381521833648536393889620514912534656006786266363155962984406390021958728339014114642274330350481953467946877487073954781762412237546122064486042814808666508610478647371307514077127228686576495,
  506414265712774124275335251229546856993514588991456553194259080875268722253925001815752654821348559875262697738582385433405320832571661344107036097738397850538948114495677943040251567167969405643104940252566046,
  -260130044289739505308256708253594726641271285936915083108067701881545971052540921663694326849720382218885574310286012580369605669963061373692820746106595056702644608958741136151741144854424119103593283775481194,
  810279148178116278283288204570626069849042880531102654552914398541028648055567586001958950191481229754414612317312668304730630757945437766129966926013610112875431870134637159310683290325403092323734375637246007,
)
REF_LAM_INT = 11224620483093729814335330496791795162324111106139867534404095458829040055658612470879232271125090807143055531250165319573538567333088904713969540797228651211031686438722156828757425409421856328831390352128447601223426478
N7_OV_B85 = "{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;05XeC0zhLh=Su+`Wa_HhvBw0cf4--yw|FT_7Il(@k46Y>92vh5uO|T?Vo4%#i&D(V@c-X$xi_Txdrr1R(a1b{SLFOu2B6;5Ey?IN6d;XAz?Zp%{hB5<+&7Zws)o)Ec>rX1w0zX#R55-gjPUDOG^2~LfbA1nRB+;)t(u`bBHHeQ7X+z!=cE<EmyXbAX7f$5W+)}`vJ2QLh*6-r7%n$7BB|+nWEdtE`MVuexolN5mrt0^#5vwtK8a8*pe#+M5H65Vwj&XC_h__Cf!w`99f$beh6VwQ$?__UZO6J?{qt%O`^@k5PYbjP!YBmV78;=ZJ?z0i$;b}xm#BuGyA6Km`k_mA3ev4kGt#wX&Va=)-KRG#pW$;RSda2ohSz`;5<$BX{_!PQu1Cx*!0+xwKWmrr~(0(6N(X%U%RF12|}jtcC!oL$%p|=_sdJ&zsH_zy~V1gGaB%=>Eqek(IA;P=va14Q_)v;*J_LQXg6;FRI67K8}P<#H-5E7d)<l*%hCFI141^|Ol}o4U6^vDrIxm6%)-?(Nv7&c-mmO^y5U~qp#K@Ql*Eo~4XL*phVyO?TZSe`mb$>Od0-krU~6`Fhi7wf>PFuC65A+_Z;>9Z@LEB7DCaIkKys_J8CFk>%Zfj$6v2EblVQ-}sdnzI^x^f;L*cim03A_HLU+K4|9W$T;|z)LVfULi;e`SNd_0J4Jq$nq00000TX)_(!UUfv00F@S>k9w?)Rs!&vBYQl0ssI200dcD"
N8_OV_D = {"25292":[27,23,21,21,24,23,2,2],"30802":[27,25,17,17,27,23,3,3],"39181":[34,23,17,21,17,15,14,8],"52766":[29,28,17,18,26,15,5,5],"74616":[27,27,17,19,20,20,15,3]}
N8_OV_F = {"64863":[29,26,27,25,5,9,10,10,98427,101159,97791,220904,154486,126474,153448,108557,113102,247710,133444,139204,177597,95931,207172,242730,88571,136806,196988,114153,243863,182718,-315457,-233022,349568,143489,118623,301550,-13737,-25588,5431,-7779,-108552,-49439,-15324,-141035,-16525,78604,198954,0,0,0,0,0,0,0,0]}
LOC_QDIV = 16
LOC_OVERRIDES = {"606":[30,23,25,21,9,12,17,11,130059,88566,105532,116829,101032,123009,160441,95141,126070,92750,79280,134137,211799,122783,222872,228651,142702,146695,199437,172870,167873,169480,377478,207831,174190,218550,176278,215757,-94,3019,-12568,-64126,-132055,-53096,-81979,-132685,-27979,37206,209117,0,0,0,0,0,0,0,0,2]}
N7_PIVS_B85 = """
01Ac09H0@#%f-%hCtF|SaKHi>o5oBje6+RKa}VZ){rO#eX?ne_Z&g8X2`iFJKJN*GebT1Mo<KI!Re0(lLwF)Ay)t+=k8V(}lzr?dum(o;O)_nvs7A%4e|w{f=nTtB2<8xQe9<bAMs10Rew$tct5xpZgMpzE?MYN}i%R5g)~0%PL}8%Nr&)v&0!ndy{eA>t)gL;eHY80sS}p^&()@4GoO()dl_2<M*QPrttfXrha*45>FfNsPuRWa=;zhHk`-pz*APaz93)r8-sXY9S&;o<=D8OxLQ}#DL7x4l#dR36%nCaE<N3ty2BkfJqAR61%4FN0f+X=Y!_ljZyMonrbENGtoL~>bhDh9+Ek2aroSZSB<GV<k7qAih8{)2*gLe`RyvIcaEX1n(_@{s9N6sOp)y6k|J#?l85io(<(al$;6?UD!i@X~D++~Tgw7a2P&aYX@{Ex6<cK|=^B_yTD)bf+ViA6nBEP{LWx^cLAd_bu~{ksPH?M~0J8n!qD7y&8C7;h~pU_4+}JoyKTzg}SN4#um&{s}aHljYKjIlb0>5DEuF!Djm73QZ$<Y!XU<QMTs~OMLZP#^jnbx(?+UTK^go<Ym<O((vnXVN>R7=d+b~#{Z{8`%YQ`qA9^i138+n@m2OY-Z1VxV{q_|4;)nS%b3;jFDWvePGPuJ(WerNerm&|Qhwa~{U4jM?WZjgUfeJ}Zy9;h=^|RytZON(ON=$zR^eO{4w3$2wUCIoMClzn;*Z%R1vfwN>v<t2{0mh<j?{r*KeB`TytLn0Y{)d@k_z$(b1K+u5h>}M>-^(d_#4-(RB$$bxGd=n2$>BzcTb{{aqz?wbAh#yC0K+Y3DRG62gYKAM@|r343TUne_fBMLNh8AVQK`8n@N$dP@>IkB-(@r$
"""
N8_PIVS_B85 = """
01jzAg1Z;?IOTj9x(2zRF?bdNWS(ttt63XI=+aUsa~Ds$>A$M2jIzxwu@{YQ$Np%IJGDgoDQ+W|So764sN9fi9z-Bh;7%mz6z~*SyW`tmj$LC7KRq{ccnfxkwsqHRDX$38zTaDzxiJ|H)=bISVi>i?8jpB|i+tkU+#*bdntKFD7GLf6%({Z63^)r4OR@ZhDbAx@zY@FVhS<m4XS>+06wb+i95u7zp$1s1>%kmiv9YQm#%@(@x%j~NA=EJU>T1An*)O00vTK~ib@lkO$EvHMg0B11$=^%S4p410JfEqaa`x$ZNb`LK@-ow0U)=qHm-JM;Q_+-!rG1_mzaNAw!(WV|pbJv<NExAT5%2|-;c7tGCpNvtb7cL*q}G;pUIEKErRri+%@<d6tz&~hgrO%or2`n`uflZiA)E<NFG9@47o#VS+lNK}KgX&7eAXCkQRhSYp262LRJ3O{1<w!^L8mvYq;y7t`=Vq1NcmrJP4GRspQzWjMBDfs!G1CB)3i?Y+T8=upqyIto>9h4oG1Dv4I#A3h#00<5uu56f}egO%tGn4*jWr&>&Z@Md@9$|I*aFsW1MC%IEDh5S%ewWE_HYkQm(_P=F&<ge*H^H#E#zJ1Z&bOH$>094_#jB=`fiX$h)Yj=_hc8X$?>a`LLq`O&aQIVmlS3xq`M~Vg$t64}!Ii;=nB$xcNK)!w+F>%J7I6d1R-X&L{)nM=V^Ts1=1|$kiY6d-aH_FH{U~T432MK7*RLZa$?7BAlFD5U`yJlgn_UXXiD<{A7}GPE^_5aGhL1I^Rt)o9d<e^mrhi!)4jEG0lFcW|;jJRxa3M6rKy1Qg#h&vw9dvS$TQ~sNsP;XE32*W+fAmSz3Iz%B(M+tC~oDKzcwIYWHi*8o~gK--F}q6pT6VI0pr>OJxz|UTv#iUY{zgA0LySb8Q1{uaYlLxpJ&E-Mhk*Z82SS9b>dR3#jQs=_8`;?`K`e4E;|R%sP~GzdeG{Yhzj+^Ci~f(L^vCv-g*Vy0qoJ
KU>a)1S|(HdxpYW-GkBc>WAG^(<z}kxzf8!N8w5(s?*Y*>SM!qr7OXz@XsAEhympHDZh0g%_{H=TL*D8bDYIo6Nif^t;tKk#<<jj!O-ep3nZB4zkco$YhUB5myICWYgRpKns3Nz>9Jj6GuE@EDRze^NWanE@Z%wS{=`2KOu|)jTa_7Ch|eax-O6FsoF80&S(e%_&t#swx7uAM!cY3`haM!&s$1E|RWWukR^Ra-itWSO3{(g|V<H7Jcm)_yz<WNvM>|$R`F@xwA=*AxRg<U^lc}~sXSkRA4{v?(S;9P)xe}QB4wf(;PhJ6M89e|R!S_$e*SJ3&GZ@DgrMh_Im)@|0N~J;M%C{9mvkhTN*<4ZrTL_`L;S@Y9)<I0DqLCqEgZn6K>J9wg6b>VL!`m_*-Y?CUD;OSo@jieZShzmLeVU}(oW%z4dm)R(v0-v8#9fqPP`Dw_+WN##ce>5z)}u#B<AF-l?WrW4ypl@aF8jKU=({J0IuZV5f<|17yO)9+5`a+8Y1~sk?c9abAiSx`l_k-|{FGdHo2^OIJYhv+!HBTf5k31pX>bwAt!NK-O5FMeWRKio52+Cbe{P>8)wn$p-wkarUSnMnxbqa&{rheIm!`!>^P{6dmQ$JaY4y2eRc*UY$#`BDOm88G6+Q&Qf51}6fg)HG5*hSKeVKITsmyUk7SJYxqN}$WMSjY*weprLsff50bLV|Ug1j8mT_O4-6^aH{Se>3wWR`oJJkgELNL`@G1xie2CyuhKZdlUJ8gHcon$YYSr2aGb+vlb~|Kf8G)DKxnHT7GYd5{H7VBwi^7{Wi8csnGTJF&KdEyI(?P?8dmVg*p9f|h~ANIF0bpKe$3(u&zMIs~i)^wGSIpUFzTo_H|?YH3aoYninnx3%ymEfK4*Rf)ElMaid2^2#(0{B^q}@0R}gL5us%YuynQ>8o-rL%A}~BpRc`Bq(;fdYGTx64b1Pr7Mn*dP7wz&m2JC{lWn2)|XIrsyCZvo}-3+8x6#Iklg&G
?Eta~*J_%yzGvnsq{IUnMYTy_tT$?0gUyqSLKEa*pKq-;Dj_2vOG%ak0Fmn}0`6?nX3U!Nq?+pN>eTGGbF_Q?^`J2__R{zbN&6XoM1l((yL<PT6^l45=0xy7=aSfrOsj}JUkp{$a2uy=iKs4|S`t&D5i&w+gv$ZB1|_u@I{nAF!;x{8q7+K{9@AmRjRW;gOO!iav#kHOt^7PmMD2^o+Fnj0Sb)aLS4~tpgt{q-9g2PMn?sz-G%KkMt@DgVZd0aBLTnQ*3YLT9!rqWdbpgJ9Ebi>ih5fu0Q0Up9uw422Z)SZ+Fotby9=P>r!}3f|tfWy}loL55_m}VzBcdan0iB0tU{Klt$RGb}IWsy>QxBR^nL}YuOGYm&BzG@V(SL8~9^-HYm%k6~;tBgGlD+MTxDNl_k%@4H-$F>bdgeqbz9Y5ufXI;PR#EWZ<15==`d*oJQAf3Kl2{tu$Ej>whQ5s{PGeE-FT9?w2jZ~_k73jdK5wJD+}0#0b9*2f9ClvzXyp2xH0R|(IjPA)!kVFmh;Ez~?|ci7b@?Sr{EbYlwEtPZ7$s=z@i56TXOEA5lV?ZJPVjSukhO_;d5EG(IN|CQhlY>~F@t!qjQ35LUO`Xw@e$;CadMqLYe2pegh*tr-CKzHb`LKhB!;X6L=-b)XKhd~8n*sCQvQR{J!~F9o&%Vcd8qFgTx2s<xKc-^yHL5tNerYiF=^u<qFGlcj44-B-|v0=pO|<j>PMhLlki4|IknFm%qK;B%+g;b?sdG2#O-$H6%sIB0)BcVmW|ZoG=-pXwo~k6E0JRhU;{5Ts_2o(K9$9o3c6-vE9$ZETY-J_@ln`Wz)h2dNw^+q-Qc>$Gvy8?^Q7^B$VI0R`t$q|Nz^}}$7hl$!|4@HapQ^^?%Y;TL5oOnN@#Cw{u8M~&_~|R>18?)W8lnGRH=@aw}$hzid9qYi)SW=2VIm@xutLN+YsKE^bSLX69&fp&y(;wUq=Siit59mN0|iCXIU|g{HUB~dLOZ@>+VqG
(LIeBcuR#Cg7h_*@or;U2)lQDD}C{f>q6d5!r7Um1KJqI6f+$5)OYie4Ng$Bv&*5H2>@xcPdSKfgTJ7rQSs;1I#V#NaP)Ah;Fo}aMd3Sa2voG*5E}KGd;w=^@?luzk(icVUmi{gW2A%KY7>_G_!qhTY$A;X4>;!m=g{VF2Oc()9)B|ZopG?QU}ULtOXL@=f*J!lW>|znI`o-y>$ozkAOLkR#A&%Bc3#&E?YNI_4Gg=7Rdb`2+h}6wGBDO=uB;Ngc~c|SAL?jfmG9-j5%e~8cyFecgbfinsA|rY;vJsw4m^wNp>KfI{mRG18v9rPO44N2NHXMiQk=j&tW~IvylsK1Y7*`!qNRe4cNm|^#6-Ga^7=8X6EV>vrfh<sW@w>v*pgC)whUoESzP2)Sf3Ewa)^|}qQvYY(1o#?x0UwtfD4=;jgE)`$*cW2&1w594={KcP<WwM!?L1ZkKIAm+2b4{*4lV0J4Zu^B2$&+VtPd|Oo`1*1vY79xc;||Ug@ro86-uVHDl@Cy3IpU-c83z&B-h7aG;)qbrEjAcr;Bi&ak_UjaV+x8N{EopXm`W8?z+ETImNF*smlJU|bP)h9yFjMua1IukMoKHw{c&lrADvv7d|dy<-#$8JWm)@tv#;K{U(HRJ#D21KYxnJJP>gJ{s=}K2aVVY?bM&kGi_m%h!SDL;V_(5D_tsg~Z5C!~@B~!Pi2CvM%QCFp>&P+QbzU4Nvh1##dilzB)XOCL)H}@CPh_Ta$^)SA9Nc#>8oIgw2CbTIn}|zm1E&Bk(*&yjT-kC^F#maqdf>#Pd|%Rwm}Pm3R<(y5pdinqgw>Te^1+D<0P|-=y*|^b`;CA^(_14ZUs)yZW>6P?VCs-<*a-5+MYngCYElz}R3Lp%X^IAv((Q8VgqKPyfOxcDw(~X;zTf832dCC&nUyqLzvR?qb_D&MnYC?0*OY4=Q|%D4ZV45FfVH{X98)M?U>Y(&x`gQML7XHFZI@3s}GA4VF#c*!*HZsPxzwRdGcA
FHw=>K>N>kP!V0)^dMLsDyt8+^Uw231qxwBGq~IJ6n6@4!5sWP&i6vOZeI$Fk*^mDFLvY9VOlzd=K?G2egXgPJuIZU`RNV9@EL-1@&pA)%asbT*Xg^%ug1j!3-hi9w@F%Mc&yP16_MzO9#;Z0cF8@`C{8#Ej>0Z#sn@*$Py+Vcr)=aZ&OVVLkcy>rqvq%EnOU^LM;QZ}g3KKxB>p-S_Tz%Mlc8{T)GuR9E>jor#|zb-hE^*R!Ccuxq_03dxe3e#A~HzcfLIsn6=c-Eud{S&6@|-|T)`*dCH?!T_z3_|v#S?m1dt1-X)fEK;r<TcLYu~A52hz9jOl<>^-8Z6zAkV55kwf&+)(<25oT?xblR$2ntOt;bq=HMEcV|l2I00@;+y+UaN<f=>-^M5f?NFlb?IHMK8ptX*c)mAf(M?TRTfVxps%Ebc{{>4f-S-NxI1Ua<iS(ExX%U?9%Fv_Icn$)vd+q-48&cfQI$LiNDD})3|$xWV>Tz3Wg1M4FNj!Mqp>lDzU9RqsSrlvKwDQdN4r!X`Y!ZZ4XuLN+4FgSXviQX%`u(cZ?+E+qi$4wsvdJZ3>!HyQ06@mvltLk*i6@T@?Pa5G2$oBmkk%u79G*Q%r+bZ22{4#br8Af$leRmj*`cpW>MjDIZ|w5ps$cgW%3nsND!R-45+U9>@=>m$Iv$tuUtvWPnnP~ZnHbv<w(`f0xzq_%3n%&n0--ip_bD$YHgo>dSrz-e7^E%Bar{jSK?$YCet}`(Rx}m0Igb+*S&;wB!9zJB!)E)c&-8*h2mhWM@N0(nLan4;KQeFlTaaVG>#bjDCq=h4Qk~}DncoZooZ7@h=Hr^M&l96v&AyzWUCWdtP7bX5Irr+r>sOc$7%JsVhbA3%a#|*iDHKg_(J$O1ZlyQGPJ{lCI!hT*Y=!IItoUdL}*kNh$`OMw19YNn2FYV1G!|nwwcK+LSsF~XcW-}`6aDWQ?Ql$fg#&fQ~@xmFwah)<A(x(n+&Z9!oBpcN4jI96G=_!
il$-tK873%Fv?tc!wJYFUq1bajuH(|KYWBpaVqYi<=6)m<ADZ0>GC^FTek}~d&!l;n=s|o-|wQt^(Ys41bA$CIs<zl1+NjL6jI4s*hE%8g~9xE*ufrP_rAiYr}fh7uk?=mv&2HL!uWBsJ}gKTr9C?s=4P)vtnbvA7$m@%gQ>HXt96;sMOJ6Oe9Ub}k<9>TgE%ayqugYmCIRe2io<QxaxB>hdIYk%j`bdDW8l$(gyf;jXkvIKMv(?~ueC)+S#sh%$R6s!kS>qZvT`|FBLk*cfuJtcs?nZzq;6U-{O4`29`te@>#NMWG7ndhQZxPtaMt~olKhyUrzkhlcO?-|Z8lfPOIm-7S2HE*1klEMTDFBDT;pBO^hgPs(>!liP@GIQzupgC9Pt<Tx3?m3l+B!nI}O{4RaQ#4^ZhyR-+_EP!X(<u8|CAgXzChN#!o667C{7=ZyZrx5f@(<vXm_m`f}ut_SzIANlye1$u3AFu0?mfXZsNpNbW{3pe_Y~+Zlix`Mvd^HwKM{S$d81<<^LE9bYBXU|DM78H}$*dng+GZH!T%h7JD9okEmK$x@TWY+StHBgu$<MPWvm_Lb$W#WiVwXS=b5(e^k3$yit9=S~7qJ}z7fY=!do3c=x~eqx(?{v}8zr!5a8D1^CBx{JJmqiK}8IaMWM#5<j${Q%c)&tY<VWcDYCy{M($IET8~xi#`hc4@^>uIj2$h0Lgdo0R1jBp{wOHv+S2Y@#2{Lw&BpT!2~$a6cYV(a*y#8?&q)YD@l`%5@HS31$@JnqMTn_KU$(2G@Ee=EbR9F(G7Tq8-Gn4%T@jy4^jNiO}PdH3hZgcXbh7PSAH`ik<eH5>1j!ciwtujUCw);8t(-KwwO78Ph)8Bv>fX0E1QK%TU=!h@z`it4@{@gkqti%LiVdU*SID7O6;paDrGHir>Ed9*PC@Z<UhAMu~<jChBf`p~S*bvU+l&zqxV$fPq^yN)^gNUazn7{^D6a<mv8!C`P#+AYBfn#>dv}Y8jaY
5I5tqtS2}@W{j1EJ>1(qhJSlVTOcvHmv4Vupg*M59^*^EB0X`(gH^@hqCV)1@V>FG*|d!yUT*QmiGy3;2b)q+TZWg^M7=2j?7idYVu%~Hkj@cEF}`94Cr(I-b8*H}_&kaym$=7(J8*`XMq5&qOl@ClTzO^<gYj=at%HfXt9<>~UPYZdpox#Q_)CL<KRbq#=aU!70Y=}Ul)_d4cW#)$jfpe?yYkda3V+2fF{)`|ZMAjLwmt;Ir@SWB7;t7)A#7&Op`@{j$`N8THh`Ul?Z)oDFVP6@s;db+R;Sqk24fLzpK;9pWFG*3j(rbvm+VdmOVj?ZPIXsSY~h#i(Eyz5ymEdun$TKv2*K?0Ey&Hb87UV7Y27-N9rIc#<N!nI7&7^^SzS~M8hkqo6FGOVIa`N)(bi)9ml(Ak{~7gs#-{}oyp5YqGhQ%Z-xs`L!wB%l6qS6+mw^W}T;aG4k1)rnoh6q{k6UMmJU1+5p5D<+rl!9%)=2U(m0&m&BR)^#6u8DaY%h&sGXLBhedwf({Iu7<fUebCK7d!M{?dCETORm2k)_^E7k2Q|HwG;b#iEw{o%TIf^>B?}(;D`i`zpyUTiSp4x$+@}xz4bDsuB=(JEkjw_&dBQf(wOD8q$&^-@D|kzJsdj+gY88Z;XD292Kf{^y9sN=df+yt4`Ir%$?bverBl9;|6(!jq7&cM%}WEq-6J#`V0R4-qRxM6oFPVP<l7~veBp}&&Po4PxleM(FWbwKfffX65`v}zNVgcrY5)&87Ar8gc6_jYRNG*KLDw?`=bR;U3<Ow9!ZqE2a_c`aS1$oxrrtfZn3vSL4)0UK}Lxw4+f@kQ5eJb6xp4BJak{}OgR?OJ=x`<UY7hla%*}|JvM=vJNwUwP2jV-E=vr|{e{AuQpRA3D;`!u8MCQS$UgAdgzM!lTi#Z=_u91eoy}jmTmh_0#TM*cx?AW{02F0L5@%H41U!(0ZQ%G(Y8!iD{fpQi)SdPI^7E8_{iuW<RwB%9B>H!01iQHA
Z-~lIu%T7it1sg`m9|tp|3=?_&?Zy-?g#t92dyl$8L#9Vb*iAw^E{cDNeeUocxClFj9tZxhvti$XI=Ej99_qfERu8}?d1Z413=J8viTp_ppF<dW>N5HTXcUGxbottkcmwOL0kep&a=2r3lpru7cK&&%9Wi$$BII`O|a_ZXA+v?AbQG$zF?@S?{x1Zs9&{FA0}q{8M9skp*82)%z#DVS7JCS`xG8YZ8Cr^RzS1-1zcANUJNZ2gq(lRS@#v=+&UEZ?v!F-xu;k~$dd*;Ah<XZ5SqDm6D0W_Yn3TL6isvs8T64H7BHYTKdi`F9#;ThxNi&9I);$TdD|VGGE^F{E*&`8D5%+Ug`KlLMvJ(!d_&T7=09|}QtfM9-V?wpta?TH03Q+|)CV?^WyBe!kET4UKWLtH!RoOq!mU#xE&%vQjmRv;a-&I$+|artq!QHNF}sj``8so(T>ybLr)#F~aN>HF`-I-N<#Phk>WD=A+VB}o(>IPvht9%l#C)9Lc@}^bV!VZ*?#}QoRSfVX%Io?{348`V*ae6tJo7XdqK}`U{@FA0YY!q_L{2PuWtXNPgm@?A%nwc8#v8sXvnvl=6?#LwOEqp@8tBE7#3|}2Y5^qnS60j{BiQqPmiMJFAZVu`qRg~-K2^oF0TZG#9Pyo5Nk)jLXaILQjODEl=7P=Vw_lJ5U(JP>-2Edb-_0CQV3VlvD8tUZ&vt*2EnOFBZfS@x77NXCGdMB*gsjmMttg)9z;o?#<U{MX*HqJfl&Yp$1Ucr{C%e?C?hFQjj#LGC@kBr}!8JHd*lOr?d3C3O?pe6IukXK*2?d1zTPe^|H}lYInr>w{Zr9qa1ygK8zG8u03G+)0;E*>axCQC>K}>7gHoHw!3<rxhx(hk#{U{ez?65UUw?M={CJVv0yj2H({o_ed?Lu_U`{v@BESX)&8o&hJuE2Orol&J&)qf`NfvC=eSV??iFxWHA9gvqwYX}~yVM@M$WfB}WJjlCAnC$_ot~|N3+a%5TG?Op+
E)r?B3#4|t7JB00OlDmiB(b7VV*w2S`RX04QfmmCG%cbu?u{GXn72*7f~FZ>jKO_~I+#=cpHS3T$QN_*1Zz+Cz7&$rtW@c4X?!L%Su$g__I9}H-OSCQj@RXwqFD`<Zp{;IA{&EX(?=Wccl4FYYM$ZQ9$|+iyAYX&97>C{CYG-FGGpTrpLm2G5F^F(I@GQ9);#g9yoJafbDx^Vf2dc&6Hcy{;oJ(EsIzQ<3F-lF^?QX~Er8tuNq|@M%8{CH)Q_a^tMb~za|wJlBGlLORFO+VPt4!6ALt6>kJ`iHTNH=lD{(?@&FL9go>k9R4;Jm)AokfX>&_C5!qO>r6j>~lggUu5+NuQKWxZM<=TZdXN)yWL@1rv`({%@ak%h+-LQ&}PS?$ld6F?*5ZX`i}(3l1wJT?n9VSI&*+OjB(Hb<Jf$>LF_jw~>D^0d4bi?#9}Yh9NxUtM6&5TAnt4aHAS)^L_elEY*ID?EIvv33yN6WDQi%G4j@J*PDZbOd}Gk-qD1`(9$1QJM@LH?3A1DU%GR{XPTXP;Pxy=|wY+Yd%CFp^1s#zkx$s@U94}<YyXjMS2g%{yoX1#D);z-~A5;tsS*Xfu-U`n&?M1(yM%H<^`{6aRG-9AU@U!&(78%1Jv(&30|%Mp1Dz`ST{tC7|O<vg7{T*815T75Vf}B3E)mIQ&Zpr^{BX>3KtL%euE0v03eFNxiA)~4dbQ%M`Gc$9gmohM!>E1<std8gKltQk~d(e8j9dDKC2KN4UI-*=#}1Tsn;oPqP<&bAtwAz<ddjydEvJz9)5id>kXA$vru#ZlOY<Y0LXqFS+uzV&z8@c)eARcNIvl%`Lh4`OnE%5Ne01QoEou0LBRpB6&bOVqOj7LV)QU=U)Tk@sWN;>^ugJiIuWC49Wqy>UF^SB2oIV}5ZYT+XRA!%Ft1$LX<D))({DAMKvI0JN?d9N<Ls49I)be!hUTocY;V>TQ+bxAr<mAIe+l3^l;YY*>A=z)L<<yk&2x-+V8p%Cdk^pn
5!q^u@yz>I57|Z~><?^f<`$#nQ9(LpV_mr$_60IdQM;MvIrTBNNFOim*SxevgCcGI@I>ZI=kn+PA*!y`*U$DH(JQ2Em|-!5^TGKj&Qrx%ZUjbxDqI(f2T>1_i;t~HiPTE(0Cm^Z{T_v)UiG<@{fx<}w$APS1;X97B=J`8IQvAs7%lTM30I)%2A-a6!?2TRKxy0!s)7gx6|Iab&C8`!nTS<e(FEd{)N$+y#luwT7#R84KIT$jv;`rVNlOME7E6$BkCBE&%+WvSSL6F=u%i_6+)yZAQ)d(+649`ULfW&7sj?c$B%DcTj`%CsaVNsaf@is@;8E*Ojh=SINGXe2X%sFMpOAdUAdy(AH@XxO?(jHUXH5IE?krH`oOr3NT+Rk=a-aTgc9vTaZuet%&V-N&y}q5AMbnPiiuu`ay({iNv-)<MJRtHc%c|}3MuexdAExXnc$;04PFuDiSL1c`oH!ZXn8+Uz8)C=SVZ;7w=bS8t*PUMcN``U@CqNKpt`&$nvOMZKfTmq3+|@Q8oY*9QFH&SkdcC%VX9@elYHAvLi+aof!xZBVe->OVf~oXqq6eswhbD@X7ES|4gC<tTb83NoVN)K}#pE>H_`0ck6eEFy+QKHPyt(dx8G08ILX;ah2==Eq0E5Lr8D~rZrb9YFO1byGhH@8>CGe*o9a_?gYnXgn-jvn{20kCoBnUvnN(ERjv<w;-#-|K!e}WFf&-lmHF+Y9usv7YaKGb^jv*bZXzYj)t!bkfOo2uE<r0lX$c#i4Gie}5<$=4w^o)o-)jxYz_Ge0k_6wP;l^>1icLnBLWhPBk0p$@f5yGyxn$UUHzhX?u<cn@@MV$kU#5{L}SwEpV{n;WUHx#<)6>ec&|qv=<HSZbhv)L3!$ao8C??tnTetG|8)53I@2xW`mle^|lYAfolZ1S_WV*4BOelj5Vqi~*(}Q>>6z;izKeKJaMH*i}i417=kf-<;sTQm=RVLNTm8k7|+(<FIlKSzi9_o*?%y`6ro*W>KnM
ekbVQ;f_0k0Av!6&H{|S{24p*3E^_?KJ3T4wR}nfDOg3*#$lxN;<^bRW{|B@B+LT#Y$PQUBSB>QKx$|HC@Xt#H2po+4IX;?#Q>}tIcbjgcN!2q`azx^cqnW8ofs9qrLCz!>nE}7M<^TjeE)=dxp9v-JvYn5o%?W5EgK`&5ouGoXW6-_)VB*U!#$z^YD(P=2(8F!a3_l|!{KZpMxZo#@70YlqG<rQ10Jp!MZbheFYc(X)a`^NBrdpjZ)}#K$(TbB&9^p1PPtwkG$m3I^C!WOUvSNx0As6Lt&xmKMsJ7cz1%!T8V_im*OoL%eELOk&O1`MS|ndOg|0}`0!6Yk`|h)st0<PzN0{v;@v0Z%ka%LU^xXWX^93(C%<X#y(uZrGq8vJEX^xM$^I>El1sy$=neLfd(V0Gr-ZF%Dd5YT)9ua{-!gNd+l7ryu=XlZP7z&xsjk*2|t&F)CWH;k;dC}EZ<)G4tt8FpXfly+D3>CLO2E-$CZWP2ORaFMy&b{%Hk~s_e7#t~)Gjx{8BN1Jk&!_cpNNGlo9t=3X=o#r$)REh@RqhQHfQE~KFx{8O9sB3;w1w}aj9G99HGXZts)`U3gM`B4a>NP@q<^CRmo8fk%JI<BRnsQys~8}s3~}@xbW2?>Q8!R|Wekt3PH7i_5Z}N@a8RWgnWeYCq%YLu#=8-Q$Z`Ar<qE8qr1A~giL@E#Zmqv%{@<b3r^LW*u&Z;KX3KgW;q(9`3BnZvmZW2yml=FWo7b<b9h^`QhfY+6(49(g&TuD+$%3Y4aZen6XpoR#pFVK>1&_c&q4imloKyNbdb4AZx2n=wP6d?{Q1IKSeCblRH<R0Ye_%&n`nqdHRd(?$pt~DQ@!mU6@dYT+9ob;0%K@{o#AQ4xf(7qA%S1K)`)?j~Z**k8f=@(q1n!fe)4bg<82HS!T<XZOLw5lv*Ezy;t&lRseu=w!u)>-dguJ!Eh^lsW>lw~d!&WqNT6tW6i^c{!7;FYh)mg5EQa=&Lr@_~jWCnoh
3Fs|i%d*bJS$QOETHM(Z0<1*y0{H&Ko}0$-N%)p@<wNG2p_}0GU0O~meG=0)P5~b9ip)M)Is-YL+Z15$1_zxeg=#h{lkRuS0eS_&g7g|x%$EX3FgUH`P?7}>U~u0^##KAB)w{U+`0D)jf^7S0u{WCQ2FzmF#X>8f(ZKr*61kZvW~wn)4o<&3utIO6Bf>nN2r8AhYAtA42z(weQflP{?;j&(CCFeo(OwSnGBO()PtXS3fRo)+N3~M_fwk(;DuTR?U9+5>=jeP+o3{ir((fTUX>eS%D6IL>Q?G~otWWahe{Onl(DFMx83_j>kq1t)x*#fr9v%JdudEW@i=Bu3a_ti_C_Gr1l3--N1{?}Xj5?fiL>v3Z;P{mB@+m?mw8Sraq)1|K)Xzt4+(=*hXj}N_k-Xhug+_h`${HMe>(GSp9ToQ7ae<rmq)koY`{YkVhV#k!#x1pFuzyqa8<<2%mJj_d(>^Ht%1!ivi0z*(CI4Gf?n49}PHuecf7K_`tZb69g<(4zFUG>pNF~o6H;K(X{hX435^LNe@$mnQ@~8{){hG1Arkh}ADh7((N@2Eh8pDfjX}<hkwTW*SiaE3fn}5~+D*5|(_F4NFB4~<T+6>tW?P%Qk%(l=kSPe-~JtIZv(~kp2H71$;I$fJ_80*O7>ZC*Gfhr7i*xoR$^4_W<R=mwz<mib<BVy_cwRdQh{Wytpmcjy#PR%91Y&Y3{vYfJc-%b++ciH%kYA(NlgKm$Rkvto+m3`Q^Mva>5Kl%xwbK!?lf=wGTm;0J5b^KJa>m7KgJK7HqEVLk}<c1tPPL#b3Ks_-6Uaj=};cE{c5JXyfCqQhc0d@}5g@DQVmGvHuSVo~C<JGaW;<!nO6r-x|GY$;wQ%Mo)HE(Iep&iH^)P!M*YRKZ%)|)N2k(~ECBY^!LzYx45dM4;UJqE@%(&b>JCabWgl~vNglXz&d3$et)pQ6S=dng|6T1uD^o#nhwars6&P_1KjnDY@r9LCUuXWXLmJ5G1S={3>l
OLLfBiCAL!TQ<hbzQ`#gG8=K^X65oUvSz-g4Uy4knjV%2NG$8M?p!;5<DdOT_be<>Ur#uttOXaaNXd<&X|{-cWPsDwW?DGS1PU>-En^9P>0jHFvvn4iMyEurdP&%7y?+p_CC(O@u#EU!_TEnXsueullLke^UWqmT1p7Sximwk!>R8-!5Yw8ce7#Mh+E0!BC))B4%b^z=ys*%B$OL4v>zJp+{$<)<Iu@X%@Uv|}NSDje@z>32&^-Bw2q*MF`1b<ux=R&-6GYfe)|QZj-9}s(JWy<N_<C2&zCAfpo3h-xz0CtviVc;i;6pV};9k&(UC3QE@eV9wb)Zs4qg{%0j|zqPEu&DR9z=;o4bl^!Kis$EJ+?UUcf#%TJQ`FY>Ci@3TKPJ1iiJl@Fj=^wQmVT~lw@LC#(!C(@sFbTYfD2_qA3!8(*?tCFqm}*c^orOlwLB@JBqYMS1F2Q*Fp_w<Equ?KE)Sfj}>q>?KXt;@NO0Cpf#TWu<cJ-i+xOfb}|mwvijps(0<bX7SJSXc!VhbD6@XSScV<C-Lx0aZe?@OtG{xEU{{RBNEOhbTYOsi8F8k*spy&$LQeA5>D{hUay<aJ3rjlah0;CjFHEQUaMBtLZdk{Mx<l;pzMXOing6-B0e<Wpb#rO-edv%8km;b%U3;fE#tc7}cq^iJn|CI`OCh?`_<EzUC-z?Q%IJ4XzikjgcEBRP0xeckGxi&sF?Ky%?TF{aiY&l=zt-Vr*yT-`)!r<pu~URNSM0g`YIq1iL_iDo_?zpJ8{+0C8&7EIvCgq`d-=d+UZEm7F4Pokvo!QUIVZ|56#}BbmTVr|^2V_CMN&+S%r9;Eq`&uHFY}zC>`d|;%@LnC?sMAik{={{t-$t&Rs;i}r}NxTz9ox6wZlGP{kO&TC1DN~_fQ<PYM#m@@fpY)RS~N1%JUxrkXZEjoc_#l8MUXo3z}9zcmGqQ^Y*zgE`vFqvE$j#*Z=W=2q={9f`)j6WEl0s>V%1uz4c1pHozkjdBppV
k<>GGJu29EL4i=0mB2g{rHpc|3C%=KF5Sv{Jy~dw6NF=N5)}8%dVAd`+GAlH*;d@ea!gi%A&aummV>>=VYZ^uM1n>%1m(;R$%1tr({6YNv;Ycj$-N}og;(CqCSIN6=^L@!t<gZhDX$Vy<ug=p-W4wA;rpp|*{pZC2rLZEL%JRxhze$l^e^WG&dP+x!L!a7ziD9Qdw2nPSua-!*9yR}KSwdC2@~FK(<AoXOt@YGX13rWwx!93Q4Rau7FoC(bLH+``l|ceV`vB!ZPNm>i26)!+x=bo$pFYO;NaPmCKh)W_H)sEd2xJx^CK$yG@h_)xIacriOCBiokfJjZUU#Ys#HuKaO@HO9LT}r^C7c}fWi0~!0C-PP|3frN^5`Df9R968Tv7*$7i(~j=+{`Uj#wH>@T453EG5l(5ltrL42?Gt+c}!v^;eShN`mGPMfj=zV}e+9<yilT^Rx*CH<F6p29ydbDpS9o>B?<yEdt{Ljb=(=;1jif<NP@Scdmi>awa~3n1G9fsoV;HYLp+GuxP~9AwAXDL!S}D(OJ0R+cOXp}v@<+OJRxF)%}3r5jPfT5Idt6e_wuvbT*F6s_NhPT~)xJ15;Lr&$aj>Jt$dAm~djvJjyr8?=NFqd69Xv{Lfm9;f~?(ZI_X@CZOQ>v{#NC}bIf{tW*S<den6(hB$yL(vz|)EmBs*fll&S<jhjC5)w0lYuBfv12qF_ox>^+96M(k|d5_<ejnjFvN(NKu(om>f5f5T5mW2WKa9pt+Z)#cHf;_z{1wVrEBTM4HMj?WPAW9wrbnvNBYQBxw&P=Zm?SEm?1*VSYz9i0uYolWQK)V`r$(Vh84Jp*?0zx1?bh=9F+Y;1))*?SL@u3Z2|CrY)(#1GOH7WfNN+CY6(=d^iACLlQigBUiGm#t>K;Hesw)kNskpg4-3XLW~RA(d8OW&3?WJSbrLQ=ID3lb;`|R?a|;XdiyQ8NJ$SqgG`p11A9o_fKK}{$q~X-rrly+m7}Ih#I@3CZEODkw
#BtmyBCethG!yr`tOUgKgelC0_ozAa>XACW^QyrOFSCmZE0PH2(VoCR5;QRW?hEsD1_zP6!u+WeJ&tJiQ89OOL9e^j^e4<(#D7A?>B4fE^di+KB3egcj$Ztbh6QA~Z>jyn$boN3Dmu93uMDx%Td1#aGc8l$V2z7(fc!bWAmw&%C=-RN_7t5iI`028H5gHd%@T$vhrxdr!O$7Ztr?q!SJ6cojJrN7@wK;Z!6GWgeEnv}ZI~@ZkK6ycv%{++NA`AFs|lyO1yKRiF?p_7eJFRFuLn2R`*ASUSb`ZP%RZbf9fIYwa@VHe#*Tv&jp)})=fe)yKT5nUY4Wkyvs?me4fZro!?ortIsz0b7fs}cT9iirH#HCF;Xuwrc9~<1@<Br{X#Z)}U;<b|Lir_!Et0Io<6~9oo5uTIS2ir0DqCq8{GXT3+Kg=o3O>Y3zWbQ|73<6|c*d{<J8NIe>Viu_`YEz|pZ2W}CqwU?X#d}uO?*)JwoL0dC$owFv|B^1wr^gHk1y~<>Jke4R4_gjYG4M{Z1eSpTGp=vRK$1OywaT6S9R>I?zmBe-kK3C`TVz=s;bXalU+pv<C~{=Vaf>vvV<BFETBfG9;KDBnC^HlS)SJ)ri7{eMIY8S7RvgtC<XGe<8}%@lEEV?*4kXe%M7lZ?o4T@Q%|q><!Dj>Ktm1h0mO&VK7@*ZFPIJ$d21{(_Cm<q)mdcJW%fUOgqfo;erapkzN7G*6zwePbw`h8z+m%7^HR%{2|tIQipJgZ$MkbpnRFbOk8jJFeqAP>=GiR*W+L?BhewO%1st5YNeWJl%Pq6Nd4J`7HUw56`Zw}pJp8SnD3my8;|;Wxj68_x6o=?MBHXv4j$NTmt%KnHB-RJ&OQu34N`47x`#;}YYiuA8=)vqRP?+ME9xlob{ihZIos%-b{eZSB9*qLaY!O$b{J_<N0(Qxb>Tk-^=R4ne`g?$KWFaZLYm?nPR;;)pK!_<*@;H(-;30mQmg4V&d+)u-w?+EW#GvJQ98v0`
i{Kg)?IsbPmM_F@oDFxEDHRiMPwagrw7iix<<!*2XDOo*QZ=1yJLFWRc?D@Fs->HTz?KPes>-XT?45ktEPT+;w+qMylt1UjR)vXe8>3K3mgmE2s(r?S&D1ww@IuU;oP$|6@N(-2=b}>~s7VrUG>(|Vvt2ApQ!0=uFTZMeie9@t`!8h+I!vtr(J~rsIU4LkeAhi~cK#v{jZ$#0{<K<}vdC3H^Ja4L*gL>vSk==`<+$9DsQIn)TKRv$ge_JeV<LP>l@dO})sHEPE9+W3l7FIuwZOG1hUA9w0X%$mg>YGI3imw?B_;*J>tv=a^+3((+L}pcBXe5QKCrPq&;3X|0P(fI*9DotZmd``i4{zVCd|Alyvnqag3@BFdrs!as5+2ti{Kf8zy(@ZUh@PPy-*r^(Vt&RD3QnW!9i3g1IpyU%57|$dNFkAjoJ)b)sPCO3Eo7MeQhdpZCX$%FT+j@d^|heNgZ(*c3Y`k6~Ans)=+W-fTBFh0_;Q~V|^wxH(N$@n39JZ6=m07?imA_D2=eu08k@<W^TI&qW3n;j7ulkCj&!bctCc%zYi(^xRYmv6UHv0*2JXR%?LhrTG0KA^^i414ivJBgP?jSx=(jq(b8#d9mxvc?9IV}$eAWn>7D2>F>G*KtQBdH;qc>SR%E~PI>+_LnDakm@F`R6hd{4rY^sLIsxx3yUEX0-?l49kc+n;aOblJYB8s2~XdhfX#H*1>;Mfi6?ryB|;&HB;xkGZgPjjuUhD`T@sp(}4I{M^TR&6MOF~C)EzriPDr7p&JwG4H(nyEheSR&cn?qqUI$#s1Qo=CMDit$XMB8cEWZd)k2Xgc~*pWt>qlS``5XLVC3R72Ts8x+ETm`<?5*H|lhbdS!UxxDvI)Ws3jfU(AQI<giQg+=~nVe{ByH0V$p4|I@^bYRPh=d0-q-P|E>ER40vufQK0$E;mKB|E-vurS`0drT2Z=Bli`<M6Qn<7f<fWvd7Lm(Lx-3GPt;d4~P8ySAm&Wf%_%p7%GX
ZhjB@B`U0TZqE}P?Ck9(GeZdhaqzPo+kQug*7b`W^kfl&HFtC@0Q*Tr`tpp^W_VxtC0r%Q++5VUjzuD~$roqin0H4Iur~lO_yTjSfAAMD&U1_CCcTD^aGR<#`|H#o=aL-prXr5%Qw+Gp(~V*Iu;=^mA9G%1qIvGOu^#0Fvq2avJJupjL3pHp(Y#T;`x=U<O0nf+e+Q8M2Ng;HGvw|e+qAzGYkUvX+I|iX8PgmV>Y4W#EI5+c)$KYXRxN@A#38VOvN4dN3Z}EYkE5J$<hL`N>V3Xwo&l4PLmm2<Zl|kMpocShExfN$tv8UTKL#WHC2rMmBb-zQL>&a=uH~l*_FP-;7ld<A9i3~?k5&Wd?`LBBB|k3^83)5v4MCI(QtH~Iw3SLa5gT`dk=RU#1ZH4EYnam~2SNpJ2{43FECrOTUm~D8mZ!-Y$I{IGxl8}4Vy}*4*8IVJEDb>O?A)bk%QDC3(q#cf$!E36l@QSrk7u9JtIs+#O2c-PAIJfxWV1a0Rt5bijcpxp;|K(um(;=bW6;9CSbf-aih%5@Ns#!0CiktdkZM{@Ejv<ejQa{@m<ZA^&nw{y6iXVM4R}X`IJLJpj*kdD&z%0CEoIFqD6bGhAGx-<xc$a@Pgfl;_B!^)-sXduPb7S@k_Dg%pJTpfMypZs-bFZ5n2C;Gf#`I!yx#)>Hp_UN3{$btGUDNv5iIK8tzY-G*>*StlDwmKXRrH02}sd^3GVj-!n6SVs{}@VJbbJ-)*6+_YJe=N>0?ej`Y^_4S0vO!`V$@`E@4cS;cCo&J7pMN*l-UXw;TcliKw{A$ITN^U=z{??6dUrUHO&1AzPG)w59?LH7N7LfF@1TXL`=|=sagYazJr}!yV5I@OMYyzL$CQydv@|am+H|9m7s2d%emC36=UYAl|RRBCG5&F_`kc)I4irSK7ee!U;l&0^dF{oZqVFx%<venH%~76GGtiM}Nvau<{&$UN8s_3o%dX>Aw@faJ5P!waUZS)<r8Iq7%)AEP*0f
p-T?TcavZt;ZH&Vx?Ug6ruzJzTYY$gJFR_fQL%}GZ;&@;8Pz$fs^TYe?Yr=2AJnMV+na>vc)*A{nXVgPGVf?CmrSCcTU6?W!1o&lz8qoh!}W}*@=#Z_AIdpm*)5oyZQDaMvcP}J5Nk$PS@{LdlN(IH2AzJIlUEC}J<Q>yxi+aqS_ISYUNA_{By7N-wur@IR8401qcqa>?sITEi(QnKP+H@C?Bp|`XXg*zsqqftdY*1kpWH9ww4cI>lP0Xve(Kr)bvzz@a2pZrd<Mmh%r454;L|wly|ih`#RWMAfC{-EjonCCKI*=;rKW!j(jD?C9}tC<kfJaj{lomqe?syike{=J=K8loIx#tCFz*MLz=VcOQ!`3ZkJv-8NlpaLg}rNdvXS0?XDfgQTZ8Rcdz1IvGheiCa?0JQ1i|>!G?`|oFaY+9q!)dci))qT2G0ed!<!7L%HZtN3Vn$*m3@2FUaDg--xg-ltxw@jqIrIV#;YCJvnr?~35)lyxm)%u4?@3*y#zH9@%C;H;OUi_$_8*^<eMPCX?Fy&%&tTk9_Nn3?FBJbC0SqcJ8&oj!F!#L8^x#nqtQZSt7Wc$zwNDIe%FA@QWG6<uMm~5j{wR0Vx1RxJ{VO=Rxi|MFr-w61G6hYQxUah5Ky#Gm=coszRi@fZ&>5qV!jQWdA+|c7F?awA3nEKSJmZ4{)dF-5G|GOg$CD7N%uC}Q-14N`<B|jQx&%c_^nFA6Bf7~#m;f9@Sb*8;cP)D>6ASrTph;LU~vo+>D*vmzfyKrr|vJ~EQ8HhSX<F6%Z=#nO$COx(XWRDVaeT!Ml|_a7+UvA&8f5=hx!L8{U^SbcF<J~aUN7Cw&s3wx*06`<H$uC{0du4TFIsLIfUuy6;K+&#a(<b2M8LtBGdV+s*#n2PO^$FgLZv+E<7K!=2NncIgw0@H`Tut%vZZ#9JHHnOg<|?uR{Y}`2gjXyB6l7ZGZk+)5+%VETB@`Tisr_UaR5{M4N64g<b)osXBKVuh0am7>Gse
n-Q-^dd9Jj>w2TCOZ#5axk)OwQZ5RMNs@0@AU%@Fb9_Or<#dlwr#7?Enuadhqwtlo`oXa4$YD1aO8TZ9lGwWTSId4IX`}vo#!iAmF_V{2!oU8GsoHsnf0&m5IpYbFpclmrH0^$4T+|~0Dw2^@vE^dNX#pwS@8qpxmq^O)5OMoOwba)c((%K)-9XO)sq^y!D5&-3(53PY_D07$NSA0pdi(4(ZYqloT>Kx#BTTWW#EKVV5b&X+N^gYVpCQeQnO8A5*<{TMY_y))hcD4+O{Ey&RYRt@&G`<>6eAF5(tg+M#X41+`sd>xhK$@REk*2!hwrrXt4U&u!q9)h=}o#82|^U!f4SGGGDpU`OH3u#M3Xe&L;RBah?W}e8<t!8X=AM2_Z4Em>v?i~zFbyl^h72Jn;QiT8z7T39R8B8KDeB5k{*IMq-R&y&&|v+lAEHelU0Hl&1(-HMAz>SN)$-x0fp8RsFSQ9DRm2ASo(#w8%iKeGPt$5^q8MXiKL!weGQ6$xQBVAa>+{?UgWYdeYv+$`ArtWYtt8g6t{4cap4a(TpP)_Mq|V0@PCBBU81JrYlob5hCbai9Kt1o;5CJM6P_Cll~DtCj|f=^7zpQFc{?{z48};GUCFp@gHWd2H`j-@6|$+mhm)G`5`~f3sE8k9;XcpXTUB<up<{%eSGn6KvE#UAF|7nSj89jh0jwGrgly1Yz12$7hU1G{tu4g@Zn55kMwe#<cwAtxJiV~x2(G+$aJ;3!QumA3D(}ge2(RXP0OQ*>R4~Jyp|>bIC4m?xB2?=!pfq<E9`eNUV;u-dUz!9ULhVql2e~HlKt6&E89e=H+&0Tx6iwrO7mE-8dR_BN-t42)yx8U&hUv1j+Ik?wpHa7LJj6l;3XY(QexUEIO7^(jIQ|mp^CWhf6|+^z*cdUCvi=JnE#>G}>!#ceiRq{89gT}RQNnm@`e?o+#GvWE=Bk?XyK{F=JRXVF!g_e16Mt}}e+kAv<q$gteyD4e)TMhx;q`KP%nv#l
u8{y*ZI>b1rklYoCGt4jCCxyVX?X)11PW%&xm@ORaT|!13W3>+77lwiy@x3~sH`spX^Pf+6T*dN7Ac=ryX*5-(XNWYFqMhHvkZ@>If0WE_JWQnKbEOTQMp0QS&Ck5ieg6Xln?*NxR>14MPm)>0+O91plN!e5^o+Bt$T@7M-Zu51Vg>=ig7c&jMAH_&K(yt`RNNdNb-r$q8E5aU?>Hqhc3kMD4UxoWK5EO@VK$C$xMCaUq8J(cp+jo6nUBI2(*^4R!6EuVL-6(p|13#)c)~@b;N2+q77Fij=76v{lt->qDHy^X|MmP-#K=891NJ_@Fs5zGN>_ll1ewPoUvu0!LS=^C>1IT#l=+F0g8YK5dV4S{4EMFb|k~>H}H`&<!V!9TK-XX<z>^fSemFTIa5E2n1!S-s3ZR2{8aq;_hARSf?w{=BGb9bxnLLgyc1c+PQ1jSU``F?1lSLDNp^I+YsETNrvo+6oCiDmjb)^SU0o{UOBYBbZlgc+Jo=2?&k!tP6@IQ0Xx-xYO5OaX40r}`%Ma%n->39CO)mx;K9>b_Os18I=U<yrPz)$F=~gd5>U+-Tfgv()A$Ie%rJ6wPJ^_28hX~Gs)Yhxtj@L`7{x=9Tbf)vz-<FNUr~q^uBo&tR+ZxtId|K!+0DR@BUq^5>Jo}jyzS(E+l`r2c3IzzZUlvniu5ap&v-p8@<E{T{^xp##`b^!Yxwm;&$OE|#-(DCa5Mih7d$;&yjH6;xm2e<xn!l@TsARXWh$0>q`;kEzk26yoPS^??8fKaeF(x7f+Plw6+3}(BlUzQZIJVQ39?~z@O9yLX(I(?oA@yhy7gC?LAj+zD{VOS=jz!$}#WRu@v!3iMaC~3`z`_+CK*QmG#)r};dAf)lI+>?myl?G`&a0GG4YJx_j?q?s4l4SOCTgEk%|)j9Y0m9~qybpiV=aM*o37;1(}Ac)P9X_2#+!(i(C%kSxglZzQ7^)ylQibBbh{9U=q2Dv$mU*>Xd*2J^Y}D|?5Z4tSG!wG
gD{w-E5q&$wW)e5%!JbceA{`Kkp7D&TmW>9MqDKN)1yVVx(X03UX~c@J^^xrd=cu2LVIohFc5KYkMlQYH4N6?G+8>J>nD;g{~8MK{}eaH?<jf%CWxnKJ-yi>IvjQb&-7qk`FzG#>Y)}P<8gP;c^Z%$nCkdhGA8nQeX=?e14D|#w$F?#k?StA_t-!MBsXzSR7>dXtGDBvOHL?psZ`FLtT>)(40HFK9sh99J4V%jV%DzAsEw^^J*kOhcRO9|cGN)SA8SOuVi$M@WDkt`3HIz36%+=D{7K`N8N7)vDRDu-EL0i8CZSY62Ejgp_<|yA*b|r$EZT3bVyAH~yW}6L2?=7txKE?M1r#mBj;GcUd5YE}BPSAPR7~tL7MOd@(~YxpYOi`ar$Np26sTPML^5e5S8m_YxJc$$sAdhvlYX&cAqexzHn3nF-2#IrULb$N*1OY!<`*<4evn*C&>%xBuNH*CQ+wciB!Cq=6(uKLY1<FI2ig=wWc=rlzhSt-a!)%Wc}uK>j3@sHg6~ZP)SYjwJ(s8qdy_d=$t0c1k^hAaIfm%9=pMA3)9uz7aceUGP7EbRHHPD?R=kbfXu8pP@-!mWh<U<(a6@jRp%iiY$16XLwIa%pq7;KOOiJtwILo)`jBFQ9RZkwq?so?Y3`G-}vFv3vp=u0HhA6GW4dLcuAbon}C1<+#zucnlhm3S?L|s;IEL9LLwP3j?7COluDVbxt7WiEEDM`&9k<v15P5Hv$airP-v-wT0En5W(N!$T=gc&u=Fr(g)e1x?wB%c`k@f|G_@Aw`dnsGG66X3Zy>+cpZ!P%MS9=#1NPvVdGfFX9&s5a;4Y5OC3t>}hczBY?OKJ@|*4n9rUR7BX<Ow>muGfPq}IzF&Ldw%`54w~8;;F<~YX!syp%(o_qI=|3~bBs3LVRoeK3_EroMP2cA0lc_iGn2#JZtWNb@U3+=uDT_ps$h=NWhlC~Benu((l<ciqawTCBOS?}hdS?Ds3jYw;yP;M$02MU@U<S|
pW@R1j3>V?!_smbdVXeF2bud%?cykxm~J8^j};ub#1pJU+qzu*H$$&p)(462ma0lei_!0rWgt4H8IKPrg(VdWnMd|xpnLp%ZKLfaF{#8Sk;wc?kb2TaLQXe$4zmxfp5d>B*Aimi^(-ELWM?w@yh!?SSN4<lY(AC7N{lz<Y$Yk8ZKT{>Ws4o_r#{0yr)v5&w0{#{X2GAxl9JM<$j%snc8hmLzS_vyQJ5b`bl0>SMV2yee6j;>BWs@Lz@``MOZB-cx`vqI54K9Zz)qjx^CIe;c|Tx@aa%gf)YdnV{>4`)#gFGMXz-#{`hrI{s0g`s)w#S&X(Y05*^G|io6_W~!ANNztwxW7XF5*ZvPiS!7MxZuh8bed*RfiKgJGLs1S~E7JB(>Ce}Yk5CRUY90CP&4{bO2iC^J4%&E-NFnUe?CXuQ0;)wtG2CO%U_346rqd!Cl@$5vXHV9rM&95*i$<hc+=_M=Z0H1HDzcW9ln2-3ldtZY(v?@ZkWKd8N}0)^}BNlmn~qD9Z);S0v@Y4h-fqBNjDfR}LdA#bXld4KQ`P}^Xhi>p+3;^UDEJy+8)oR}FVA6r;`w>$WHpV8pAraLEuWP6k40tQ%7CfdSi7N|P~N64`z8gtq^(v{#7JWdDRnKOxUbv0zUD5q+>I*z`VOxGw)(R&f*iRWJ&r|w(I?APmiI)-K}1jq(OxPmP=3+~pG!1IsTu<FhpL67p|nmE_TdC=T_J5C+cC~_*JZz;^mA9xlo$ZV9lj<+}iex3UEhZ$kSx1Lm{wi|Jkxm<Yagy_Ub8hm1woAjKztZMZI@&dd&9}jXmrZb$co+VNLhCJNR2DRfb)v^O)^yJ+>k=~MkpfB>3D*oqkv3dXE3YOW-JN%0oPMD<09^I7tGYSsJWD<&%SDXx^Dr)o4Rs~){n#ipSflbPw{0z(1%r%OMhbD8Vpd>yD$T1f%opv&=l0`-@i1Q}tn#)6qs|+JA8kq_nUgMZ|%HB=70&CMY7SLu)D{_mvt$%4!{4;KR
PL=t~jNB_16^bpjd{zkR;1%!WLq^Np2G?goz*C7>G;#Hr0Bz4T|2d_Mq&-xWLdT+j>ycvmDnfC>Wq_X(t`gk(*vm|NZJ6aa!mAtH)9Q8PNqi8)ngYnCHHgN-u;owKgA7OI3=?f)$T|cGeY1|lv#^a#oStwCeJtApuXX<9#&ZMdw-(8+@jX&|in#Rn=K7+ZRGqjpg|J3In6M!UASU;7ER5gkr_`u0D-QPee~v_~1#r_qPsLz!n=n?LG3FP+6RP;TfvC(+SqLi^DoLG=KSxQZZ2CJiFU-mDo({S`{%TjY&D^x_K*oHWjMir4;X_;f7JlUN2kL(QPCQ>9pTuX}@p+*tU<r0Vsxe=Z<S04fSrkgJLm#C3$93j0U<cf^`J=NJW<(g<hv{2+{D0>cOfdu?Fq(69P~v(XDW&IGywxV)>oWp3hxC&ZrMVN**68<T?c=a}^FgG9s-T*I%>!S2#$UqZhOled4x>~b_EEpF#EixIa540X@=qc9Izk-YeUZ3zpx%$q1?SRW;RICSfTEq!_XUShLk3y9It0AwEwi3ksYO7R*UqgoI?K1!2c2~5bcVmDs6K=Ps>cFZetKW&S1Iaz6KvK16kV<1gb1k*F0&Q9ip+Pip=+t(haI)?fbbxE@I+n7$3_~kaBo$@5VY5@GSJ$i90`%y2rmva@*zL(N*nP8u`zziKeJ8gXYQv-oVbzCj%shT;8d-9)iJ9Rk$+rEji=Q0X$5^F#`hK3vp8qIOduRXye*Wd|A4A1oiW@Lb1UN)Lc`hyFxoORhKtWjDHh+MMbiZ~r73ox5q$lP*4*L;PX4iF<PnM-*{Xp{l`W3qk-B5&MB_AXGwY@WJqnA0YraIi6?1aXb%>nX@QM;gS9ir!cQ$=Mg(yN__QIDTW5oJXIJ*{56j0tCO3%|Cmqy#m`9>EeP?#vTzk;0|pL4+n#EO#=2b|RSw-3I`0FJ;Vf@-Jt0t{W2TCDG9fBLUn0jN2CewIt+#N!HGD%h4C2cymj<mZ&h;w_np
_NYL1^Ix~SVv_?4xJ&S>@}$^?U^V`8<GvBNa40sN*lIUoP@A;)jx;6DOP)uu7JEOilgIZa@eR}h_9ZlIhB`4hoB?C?M$pm5IuZG@eMU!Sl3^rx`?AHcf4~vnT2)|~o1wr0HF;9m!47G-7(oE|!}G^kTxn;E&t%hIw4~G*{I3|nv;juD(U3%N5Gp33^H0>$-j68vx86vJr0#ZV5}JXJ=_BU*xR*k6SKJQM84Y(Lf*Mzx+`}EkQEaTi4A=#_`9ID47LX&4ve0Eb(#v>11O&dAlay-k>Xw3K%eaUbZkJQpHEzK~Z-k7@pkK9w5EE#w$>DQEXr99@&naqLD?Le{Hk|>}Np06uRj)nJrpiF1C>roXzRjnO-s0!QMc_BvxtipaAi{P_s7vK{*{yf#+b1Nz59zRf%Kl|E`Y<wUGL}jf`9+SzvgqJ@kHm8b#a{ok)U;}0FN~n`mX_Da6vO0N{%fHuYdM8FcFCwC9~oT3e7wuEdQa#`dZz>swSU%VR^mrCH`!MhGV0x-)pfP=we(u~Ff8si1mXZ?lEVgQYVJlY-E<)}ekrq#n%t1AyF_9?vuZCE$=2);m<!Gje;QyOcz|0V2WOJ*gryyEIcdZwYdZ4z;~zfCe~No*G_u7=M?kv@Rf%iyKeL&62(3)pyA?7emeo9)C;mrl^BL5kEwQRdHWw73nWUP2i0+A~07wBD<Dp9)_9wkU6|3YCR;c$rw%0)$7H+?APeRo_Xkq44$<6aI@#QQ1ut<iVV4$NT*Wa#n0D>5$@;q9w`hNyg)WYN$l`<ER$=jpu2QQ41R$(rM;}2x-WqlB3{CaKnw3z^K;V67<wJ@T<u9@D^E^R$sz%9~_cBtgTe-~C~g$5l`_0heE8z{2!4KQpSl$?@g8a`i#wZjByl`PEwek%QRmwAC#JZG%6R!5P|?1a(BBKt`OA*JV9zKiX7B8?+}DBV5KTVK^m7-$vYEkS4G%}ouA#=)UkX<nZ#w%)RU6`<b8r$nI?g=gKG<;w07DT%O@
Dz_w&P<PV9#mdgDnYEbds805LL@e*le0WIljh<8!=gW>oNqe!zM@p{?gu0-e#in37I2&n6r8&a-H2|@2G)0gEA{>F%xE@@K){H?E&P7$!o1UxB4q;;vJ0}59n%lyg`SyURu!ODWrFDoNGEAW~2@^369zC$8QtMGaVLVqe)7TlL1jvS-=)uLQ!Ea9J(Tb%l{qB+4)lSXqOOnKe9xbH#$d0>|?Uz1mU=qaca>4pu3Fw7<)xj+lRY=SP%zI?ae9h@2*!niWPE<7hQWF~L?IW)-<0<&C$gLeCtrtEliT7q2SjX`I=%^Lx9{?Cnn$Zj@reW9Hle}ePVax%9M74}Qp;IXCOyCb@(`|t%C9`v!C_C;wZZQo4!waF?nlRzK6LRG^x2IGl9rfEG7(yvA0V+Bb4{!$0ag;79>Yp>LJo#_Trf4k8unn9O;+hE58e+w;1&8ubEicJEd?!00aqFk^$=BOojk<eSj_TD)NIn|(!U*+VpS726Eh=yiYSrCOc}YHo)VBgA!>hj;c&q86TQ`@4J^i<`M3rM02|#sC%O#h>D_w3q9Pi*E2ZR}efJ(QWQ8lq>|8v7aThD!dmj=BD=;nt9M|&($XKva!<+@L@p{Zki|BW`laczCjx4ZXop%$8g%%u;4)r@;LWkb}xW2z(3c72$Z?Zmk$Ug5Z5H36#KS|#qtwr`8sa9euh^|-Qh*38FvM2Kw<;QgdDT&c`7z(nDtt!1n&D?t~KR<e^|B{n&20@_^@hSgl7_W|}YlQh9;dr&gr4`&DC0R1tO7{eP3vzU?>n{Kw0T0FyQa|H$2yBTs9JHtTSQ2uG%Pdm@{7KysLtaClQj`Za_sw8<`I`LT^!P{y21G$q{t}lileL4V1Zx!Tzt4Yre{Bi3_gJsHxcPQ}X^4af)!S|@G%mDIZ(NCg4No5g#CO1$(m*Aqa&FACu^NUd_sBnm)RuiqG=lBj||4B(xjYK;iadU@BSAeH5H=X=hHUYIhsqpZE>XlG7=>u5x=kzL+MDY3d
Ypwnd@yzq-F!4uJ<Qd=>_EaD-M~ZfTXOjxz_wdAvSLoZn8va+b%TEc4hRUjkrh8YX<Ep2D;uf}&uS&-wBkrcLoVSw?_pFifI{4c2QlDH<))SuGBe~ZIGtp2-oN)Eo>p+0YXC(htJ{#v+Ik2_9rjQa8YwrY*+xA5MvxX#_dsk#0MidCzW$wN#?7>fy5h=?8gNZwGhI+VL)r_hg!V{cowECk5sqYHBlkYtP^i(!lD*)2^hg<b*#Prk5PmIx5IPCo2m7wHiM{ZRSiO$&fuhA!p@G;2xqYoAba`{}=%$KEMWAf@uh4vn1^Dajgh24vhF7=UqyyPMA-7YzJ7gtFSm3kRNhs)U9@&*>3$hV&tBS|nmF|MZrUp)Y#)JEHIrjITovT^)cY7C=#?jpk58}to!Uyj>O)6s21fO>1+;E^MaYax*1TprYp!6Al4rvB1-TXIJ5XzaB8%@*~w#~+hUs(VAsk|;Aw^&V#fVMDjia~kL5XO!C)2hhADdd50CtF{#fA}>3ZBi!`ep8YrUl-7uP4ZZuz(@il}Vz9<_pV^8g)xT;;R%iFJGH4{iP4uIas0sgs?3<BAoSM5iR^YWI<*ElYOiO8+W^LVCn#-^=p&_Sh;qiqxf+6I<C<X2<+g?b(AdVCSePGhA3n&tsHN*R2LO5xOXFkEQ|EgJ(FquyVrzc38(ofxBa;Pw`X$wK8)!?SVP2gmk3&MF4I))<qiQry^1~1@RQpyUvNJFiiW$Tc8Y}3YgN}H-do3U|zgnGGTLF7PzIVbma07fLmFW=Nq?Caja{q!n~R(s(1CtKVS=JuHy1%)|`u_toDCz8)blBq?PcgdckxbmmEtucE&1pjfEZmq2EKyk<Ia_|7;kP~Yy<Dcl^8v5H$IZlEQ%snbpYCKHgQLXg%ReYP48t&7UtlI2SZz1#8x@nsQyxiY+yHqDB{G2`+$!FGY`QHnsViv#(7gQD#kz$Mm|5Icctky8K8H=Kg>Vibvbk|DKMpuE%up5bc1jjxggP)fZ
vf^1X_`GP4LYg&6NSMgRdGorJ{yU8l&9^gmdnrl$8!N}KVyS97no;@oIE^(b%P~tSwho0tk>YQF-P=a*(oC94h*IdCqg}~HHRCytUoW)6o?h-8XWe8Cwd6G!6uO9$)A{WH?-H^PeQZUIQ4hEt8bgrUTz+S>%yJXh8cK+C;H?p>tJlqt2f7m_0hJ5zxjsofSQJlQkdR{ux_YyqOpey5fN^)c4ja1`Oa+FC5w5{ETA4nKR$(`kb$nHQF^AehrEgyz+LvPT$d&m$zTI?P1#rNpo~G+KFk1V(qFHe>;<!yYv%dLa(;N1;t1cl3)Z}}G7)P~^#zW32JQHSd2UnK34-wMO|Ax)Jv0xrM)NIv@_TBJ67!&7kaW~N)6<#6+*@uPQj12ZG2g^B5d>Fk)EJThqdgqq`gD=`GgWhfYqINk4GJ{Td5^1So9h;phVPC3;`GAHamAebx;w@mLwhIRz|D*?T`Fy|mP+ia4>`^IpbUmTH7v14(bRXp{_l6GiuyF^d%n80?Y!K6t&$@d~*n6}juJ|WH7EQ;547~XM^&>v75DpB}G|CW;*~7F%+MS^WMliP!bqXVy)HCI4e<^|6y9r;vOu^IG2XT0!8o$H$Kh#Uhd)!DYN6@*wr#Yvab7JDH?iaETLP({rTWXeZa1J{CkZ3J4sE`gL-8qL7uSFq>bgFew0v6FO1@cX|7>z$dmppd~T%_d*(lcL_OK0d?r~oUJ{%B`C;n(45hKC9<L#_TVR4dX)+0dy{K5AW7m2=~Y9;C;4mIsJr1%`Uf(FU0O*{N;Rt<!59H3I{(W3QO)K(i4_o#W1%WLsKbtwYGH@+d#@qDLF>H;qLlXoSDci8<tDiBe?ZxSXgUGP+$XXy3PCx~4bUZ*4G}tL%<%mW_i)(ZVu0O`O#R)2UdemBHqGHSSU`rKW>*RA9y?VD3>D!4W1o{rMA}xdsF1a26q;c$yO_9hzlLe;~lCGfOs9L~`sWZWp6Ze;VVw7M7@PQUi;WsM0$l`1-;-a;xlu
1~2rket6+D7oCqfF&`~3jouZ|@;jslWtf@iT9LOX7a&+%vCJZCFwzUnM>1L6rOIu1Q;{PtF9^Z?T%$c`GG5D;V5ZV;xN;@nx@e?=%=}ke7bi_@-`vn-2V?$qfdIURBRt#6H0tD(pG(``M3!G5Yl~QM_is#Y0;oAtsqOnNuxcNZO3jAMihJRcGk*QA0LQLpnPz_9^`G5HT;#jn>Qh+*13r8MtmP|;l26ngHjace3S{8m*qO`<VI?w*<-ic)H(+Lj#J=$v%oDcucC$8PWn^|L1*>i?+%a*SV*zT0s`{b}MIb|g<h8F?{8szZ`s@#rFu|!o+e=j?7H=n=UV7HV&UhxLvm<A-<LF{vDPM!9|NbBP;Jt7@E<-Bzux%;GNPh&U%mq*j8h0n3HUw++lILt;uSi@;th#QPg7cl`89b@ws(4#6^D&gOOCHPuH#y^Sq-rW$6$}>S#UnTv2=RguN7N*(1CNYH-``UckLl=m`yNM^!z~eG>_f|izAAkhv{i2!a*8AJ_zd;{K%xWY=#@zVq!6k1v$B_65=Tia;~>_3E+*>Lu2wf=^{(>NrDfy^%(YZH2Nrt(K{9lZwJ58}=fU2K17##@r`er+d>2bhhaD0XGVLN8qGqpJ2X7_laNUpO4q>f%xV-orB(4gOvbK&BcKwVrw<<_aVs@dLHu6!w4h?o~#V&jqS7ovOvdQpPn)Dq?`6b)HsQ`I;l$RJ2nY0i$>e2cZ!?&m$HXzM`c1_@t*^^Sf!B{G5P4Gf#FoHWDrJ_?du1A=74chCFay-!pWopQp+HK6BCw@FBs~B!64K<Td`JlCAxO2@1n^5G%Fxl<`D4_wef6nme`wQPhX=8k~3wr^(h{C6PI(?yG)#(BEdr4GO+uJTj_1u2e?Lhy@A+2O3(!_N>w#PT(MH~$gB-How;4(b7BA&*3X%n+!(VaHPV!0ppHLc_K%<&^q_9pkZz$R<xp{yT7l7lVwNrij?H9sb4x!!+zd|w=@yqq*jW^$tP-e<TzFiy*^
(jLE3hM+`gx9L~<e@)-tl<shDJ2X9$A21gERydIXQAh^cBj1`~EUy*bFoHpa#GgPbLY&Xbb(LmU^4Jm!^x>~0r^Uk~UqEGD$YB<g04SGvcVI{R&0TY`Q<Zh<eAKP&+8?cxuN4R4eRj1q%^z4LX|&6Np-ndHrJQBQ15KvMGxc;5ik0i=SbrpjS)L@b!fW&vIwRskNpv%E@J15F@I~O4>ar<PVLcx^5c#Bnnu1&W6Qog!CS2?5*kf#bd+Y7f>qVKYZkhRR3Tn>ZLzUGw_!lA}2MgE#TqYElMpewvhrt8!Impt|M(NyIBWKt=w?%zEilnqp$2rx)mT?Gh@-}Mpj&KdhA!)GPiUQV16D$FI+kif{GOo|P&R8O)ZiKNz-)(5l)jFDO?>%t>(~q;$-$?Y09Rn6ZFJNqR@Zu*QKN%pHuQHOMFa@e|-3turg~E&mQ_C9sCwNX9FFWbb7%4XSblzay)&84}&&F}G95v#yKuE8^r^5*As2P5{0wa9vx{<k{=1NLBF=}8vcdz|v$_3HBaM5b_o_?b-kDF286j0mdji&JD$4GnQiY}60QHqTsyburm-nW%_vc#)fy!~KiIUFygX4W8B`4{w$w1>B2U`P_5Clt++;^$B++YjM0#`pP>Y>shM)mA^A6oiqQFbE*1PORZ8+(Q3slvYZ)7!A8*_y&T@Rk2S<vLz7P$a~w0)j(?i!krIyL;cDGAMpHxaaJ(ewrEOXs$n-vMDyS*teoO2S=@HtgfVIh$fH=Wts4-v!(1Fi9Z96rtnybxIQAnKLwrZS`{*#gB33s(pb?_#nM!!FQL_9EokwasQkRf|MODzFL|7yxf9uwD$J&~O@423<gmI>m46?nJzIF^<RbVeod1dEke_R&~-fMIkuWd10_&=xA#nNoE5Wx<nq0mxcZEI&jh|8Vi=w#F`k?z*r8*;5`ljiS1*I|p$=YVt2>9gHFp?D}H$LKP|4Pn{nkw^a^$fk5Y9KElJS(vO+yDTIUS;9<!7TFYiolN*Y
gOG2SVR*!H>;A_-lBrEU*wMyRgr3b(WAku;RX?Qe+jwVak+6gmxe|J%F+CCuW+H)7-#Sj|$^FDA`O`=fm{%x=ZE~s>K*iD$(ytD%OH^|B;{H>Z29k2rCUelGe=-)5-_K@92*eKt#+{Eju+!e0&kX*#i}F?n`_pD_4EEQ&@e6@iLivo-sdgrt4>W+ACYhmecSYEG-_V@fXNuMF_MqN}+?p{H4h1IjghA!m4omMkmsr{a2)d5VzBc5-tT(l?{GpIO7p=x3Y}~62`arfW;U$<qi{uXkCm#$Id0)H;$Sxr(s<x;gvU&M!Ve7^EC0Qq=!-X;}4?wm*yE_#3)*Kt%oNqPNP_gzwh;4~1^MSI|foKn4qCDOnPN@34upq%bVfbF}nRB`?h5Z_ht;ld{G>4WVkbe02XU>8QQ9WM03_a8?FM@v<=`S5*gJtE#jD2i+gje=e#9HGNXpA&GLE`I|gCNxeCt@=$o;Ek*TdmE1wFm&8DNZpX6U78_KTB|-gVeOo88>35iqcd=CT)r)^2~U{{45%9K;x*J9D#{XKx0OGy2HPdN_{;kTsPY!dc@@CkCh0UnBy<<_dnGtv6%F9|EOHWMEv-v8>s4{^-##;;c~+4n>yc0!MyI069Y?dSQH-kd5-AmEpgi$A6Y|i$&|;_myAsK=D1oy@ySg+Am=W0SL#T-16ec#>4VvDtZl^^CLZG&#3H__TJCqM@#WIV%0UeN+ofzMHq5X`Gv>@J*E<8S?%Z?EZ7eM67^(A3hYe@yrbr57AQ<z@gKyl5cRg-Wc9(n`pDA;1MZwqUrZ<NGDuzLQ#F8po$uBTQ@hXIpa)Mco|B>QdSKswT$0A5%?5;8rwI~ReR<&%ksq*dV?VAkDB6khM?UJA!rf$t5)-9276Dj{ZNKRteOnQv)=ldWHHx#`EyPW%;vNZj(rt{Au=OJH%Xj1FiVyljIr@>D?)E7-9d}44b5Oyi%)V}_9QMs8@WaTFqOnn@4IhjC3NWo&6eC1rVc*z5*X7E>n
!IgsOQdc2dq<V6Dn|J<`;(B@oB5|BhCm^n~lGO56CylI9cQGBIsUFR=B@9FWnIEV^#F%DXR=8^cNZEWXpQnmHq9zm`RN&v4V>HLDla^7u0mZ}R=Y1V(<feX1QF|6$k9E4u8hZ^{;spFG`cplchjflwRX6bPSh$A8_nYy$pS65?;~oJSf4P)Qeafy<EHfJNbEHk+O<2c7Qcz*fse9<wi{otO|F716zIeoojq2Q}Hr6@pmyv)Pp{N4cH_HkfvfHDs_>Wk()DUnHI7uI;9pER=K#}Dwkadw=vt+uo-47j>>ERN-E?Hk*hh6u2NR56N6QO)O$KUFb=Rtqe;{0XyyiM$<w)a^K^G){k!<8*Eo_Kh^8`kV*$bNZy^YxNROP?CBuvCel>4HEz#>ep*zR{7!*>I$YU&YURY?EmvC$+bY*wjwHCb?G%)sq#AcVYAhKT#Ev(|3*DL-xKlRnY0GAD{OWfPhd~^w0qkXAp!iOD!tSjMhnZja;A;Fo!1SYYRG-*R!9p>qEaHvhi$-jfwe7%c8WtuaAq)V$WAgSxOQipIj?(UtFhUUWi!AdkvCYHf9a2%<)~|ZLeiBIg=uXvJ=WAGsgA~A;ve071TTzRjYyLTNMihXdE<Sp8l<38*yOST&;1@@#@srN15UcP^KKSU<)^TE+GpY%EFL^b7h+(F2bS60;>H8pN$krcmB8&!tDJ|H`*=$kFKqAuV3Ub<k6A?|95X?8f#hcB1JWxM_8QQ6t(gB`Jn>S!o$=Ih({zDV#n*BgLE@#TNt=|cj&5J0`8psP9=avbu}R8;z4AK9rFDm5%<}Of>?tL^*ARZ7k@*H2OkN<X-N_GZYbu6r9n)EDblO-I9aQTYjVw6_}}n8`}tbjUZc{W9#{}zQI30m9;sl->XkP2Z_#pmPCA-Vru8TodGXLC)9=qQ<!shtQ{GyBNXCchctH%@wXOLSBkCYmeF|@ms0MxcTpYtL?g~~$F_Q2+{iUozgH*@r@yEMqAqLv8nf2qWCtAB#
#6ZfrnK7%Bw$@QDX5Wj9Kv0U*FS)G>IA-pSOOB8H0}%V5w}_oA`fh6&i0!o-_%erj_G|aA>n%)2!VRMD6aou}Ad>|G#ZV=nAv~@>I<ZeeTkMt<xHP3MI&j}tgRpc@C@ko$ZP)KuBOw+^PQ4aXQe3WnZ)edLB(vrKo8Ba-!M^FbP_x}yJ=ki$f&T=Lm24J6e{nR^ZK6k>t?0COP%4uJr1olPn-CGYH$cYCp;hSr&D_4cx&(xt3+39Ssu01lx4hI8I9ixmqblOpgZ}A7*3V57K5II#o8VW;lxZjXGlUAt*cZ1+H)n-B+&$Q}f=Us}$G(cp1_7ssqlwHM*MF_knH8$`G!j(135N_iBCP{f6oGuL$T)lv-*I7OIS5BnE8U_Y`#~H#Teot^`xt_Yo5}wsZ-Jg;hHviR2Yg;=sdmd^J*pSC0F^|4b1+K00nB_x2!s#Z@)XlQBR-vRh*=<>=_Ov`*R0X^wm5dskWPhD;%M~9m!UPBDIPWK2$qH??d)lkIplB_^!D2`XftF?8vAji1|o0)>#CD>@WMNi=OCObkaq)eTNRAUz>@I4Qhe|rk>w|Z=J_czzO^k@FVJRGR1g#ND;ApA1?HRI%nhO?`h5BRHs$lBdqDK(QLD?#1>pKBu#0;$@tI2N9H^rjaaGP|!a8pqoR+FC`HN!X1=>_>f=OyF>jN&ZIP}gu6sZPiQBfi2;=!`C<uAs;>~GPA%;A)855%q%bj%BNW$IG6#z$(>CoA4>P|wMN6;)HzRt6vnJ~+5KW6x7u_a#)h6L)3Tx~nGMghrSle+Qq`cRu=tQH)BqAiifL)^vkL;sJ>aA(`7{Pi^T6zx+j~7w0)M&c3J|ugb%t5?3*(^_4=+p;mGEo%AvR6im+5BSi?%)me5UKsscefY1-SxcO#BD5HgS!};&T@r!A_*iPPsP%x-1fqBD@Vm2*%E@1VjhhQ(xEHyB)cUi<Vwr={~Wx!}heO2h%<NhV03>a`<eaJN9ZPkrpp}<b2Yv4%>GiUUu
mu@@h9kLYoMCyHkEF}nnBm&w6XH9R55Q%=EBzd(PBI*5zdnnRK2tfkZy5OOJNx)iqaaf=UQ7=nI5P492d>E|pA9*JTzqg&Xi3wZUvJ?G|O{%|7^k{1V^i=E`Vh$#4NZkhwQ;x^bJnAHBTJxd^<`2zZhuOlmx0UWQLzEy4J8&UxFGw7WJwgj6@r+{-5>hjWoO@z;g(uFL1XDkOYPIBIhX_u1tmbB`E$+#!g*JtI_W|q13=ZlO`Rb6@L6|R6d}pRneZ!*ZHe{t41SW9bL5?A~^B01&_WZ#+l7OcLR9SS+9zUcRZB_$L3U-!~6fkbMmVm{?XjtC;Kk9qc=GUlb8pK4g)dLj8W0VgmBB~}@*599XZxC(*E8V>oeeOhXFZh68E~Zb^gY(=LXSU~HJ6u#jXI6j6Mg>ZN{t2w!jxj|Pt_#Xf7}Z@b&p(L)WQZRx*?ydE(n0y~@(&GKqfc+wS#^}91qR_Q-%FBhqIzhI@*I0<E=FAW+V)Y-DkG|EhmNncX{x7)!_kX5E%LKNlsinxjc9i*wB6U&*lO#|3SYTeTGp&i^z_P2b&qYS4JR7H)R?&eZbN>5$71M^!kw#w(f_!pK%Gyvq<sQ3DJ0*u6gz4ZQ=7Y5(_jHaf{&qW@(kI9d)}YQXJe|6jq_F{YEjw&_JQI}SdkG<7FZSb*@dDdNzEk?kvpeTK+j!?x*HGFV0UzJ^U{Pq-4rD2y_9p5o(%3UT8Oqam|R_J-#GY}@@9!SiPYcXkPjVTzYyCg$#6|;^4r6UE^htyMh*Alz(u)}e5b8fKBYCiD{;Z$ge^9K+B%H=)E_gj$y=_R_ab3~VBaIz@QY@VW?5a)hpi~FWqtqzPwP8>^&nE9qSx|{a$ADMk$)3&L9f>m<pNsx?B%p7I_Q!ThszvZbo;QqF-O&SDk*wgB?4p;Yam#150Kba%<Te%O<g9@%oE{!kid4_xQHW@4tz10*dD7`AO^ShQc-20=04F@dHEfSyvH+uOaY|y=HehR&~wQ_P~4#!
6^9Wfa4c4~OtSUmq*0q6hDoJE*WB<gc)nq21s4<h=*Qx)QcJZ}e1hL20!umLmM}kqr2qA**WjWNZSUR)VBEUd0i$RwY#?s|sJ=<(9p42vh2S5%)+ZAm|MA|(3e?(yP3dqF1@CIG<G5*ZasOFWo&oUE8m3`7Kjy-7`>vF2^ow;%8l8EDtg!EL)ZJNl#Ix9*(4RBH^_PUpC2uFX3Py)<>W>A_W|62%N(mtWG5fq+M~a*`d@U%(I>CgWY86oT<kcGwR#>*r_iOg4to=gwxGh8>Xo4G>M1?Y&c5mQ*OS#qF)qInAT&Yt@JYhqn8}hMH9&n_96qQpOzfhmN@AA^yKtO{Jt8Ih6JJf~McV(;DN~CDluw!A2aJhS6_N6jLBV7(~y&N+rPUSMZiv-F__n6x0WV2APdb~sekNUG2$!Sd3d<9Q-1B(zgkk#xD!jtllYxbiLQgchM>^k}2gq=oR>BAyc#I*#fhej*OFM%}qv2*6xo68hR2CRyuE?|AE_N{ZDm_g4wkQWX2G&hRTB8n)TxL7CD5|4%&f@xqRqJj0JG**=)U<S4_Q%a)D72sYU*9x%5H^#y|D)k`q_ATx0HItrCwurJ~EA&ej7g%mC44_W281R=?5EzC0`WCcrC)Mz_u_b>EdPK6x{!v!~3h-(l^MNmI2@WWBvLcVo0MRR-v~n70CiG}BP~o$I`$|F+w8YhpIX<i@wYV`aCInhdit8UmRC13U9tb}~?Z*h-N7sBp{uisAas|rsL<U%C&!tQB&bp18t9=waM#g5Yte+h`Q7e=PsFWPvC=?Tj$(1aM|JoQ)G^&KhhJg*BKjN;dd=Lm4T+PdWy!r-Q(OSQ6xTK=Ro|ojYDY1JO-GKq|IG=x_Gk|4*X-K=cM7F|ooqq)^H3D>_|CD+*b@g2<<8gEPBPGwB3<3^#Q^Ex}#>}xJQyimjS<jp!J>4?tn<pBd6Jg!4_mE;L-J{sbEzI+1VHOyO;j}WL#Rtkeb+Qi8qUGBknCQ@!4wO~;<?v6w
%%^TMf}xG%T5!iq<PbBW6|c^^-ZfE-Wl#^=TD-@2VUA3!yci?k;#K64O^N8%K{<;~gV9`ARQssok9B?iFS6pa{~0Kfi}1S<m`kO9q+UbhyqM#zQ&PQQQjEH(9)U$WjV3F`_@0{+2wh>IKs-*}k;_0g{bkULYp>1e907)@7z#8<p<2-C?0gDtxYR!MwWzHuvz@~iuvLgfuR#xXANlK@?3`^fYqHksc~bG(Q+=lzWma6a70aJj$T(S(fs^$q%$(xOu1wGqhQMz{9ahB)QSfaz4KgFb)9@~hjv)BFhK=qF`xp*%9m|ypr-kWz!hk+}v>sY6G$#vSS(|i3{T^4EK*fcX2L6+Xh^5jAW4Od-9wjIM4k8%GefGskVw_)E!-wl{bk9n$9P-GLQPUVS1ne>JsZbP5YPX;$%NpnC#k#Dk48f&p5}WRH-WeU(N3{}dsW?4={FhQj;25&?`=L=1S9OOv8l}WZ+g_5S0N|3<-W-#nP3qWYK@a8IJvaRNNqqca!lhAog3<pH!&7(|($E}+H@QIH?ow@w3ucgkPvlu%{(Np<0-?p?yKg-AVHDP4gt^cWEN&g_I9Xxy<ab?ur|p4u-5KwJ?#<9OQmxSrEy`2{2_m8WX`Ez98U+DwU`DW3W;O`I?f!A=eO>*CHMv*hxy2Effx>WW+0=l3ZTtvM9!?Z9TCxGu=MEV{i8;CS0dyq!KSFxl7l!YsKnXv>p9yz8ugdABi=hsk;X1I5wGW<VxqTeBZUlW;hm-F7{iLkT5|L?5LU|0HS<ldI)<u+4%~u@z47t-A<P38$(f<2pcJD6pOfX^CS%y>R7H{>qSR`>Ac2S|_qdMMP1LZ4#aYv7ano${ZW||&$jbXfvo-b&fzeF$iWopUX8yAJVvK#DN{P2=80KQ*7A7=6NpHm$bHBzZ03upvlgFMrX?j-u86fOvFuESWwAt63AM(vw(^#b%f8^~5NOx*mC<Z!|-C5LY)t~&lhP<D9t=v@Q~QY?f9Qd7q0WIDnBOiJ!*
IFR_v^}XJPh*9~ukN)qI6z{@#8gA9P2KI&n6g`EyZyoZTmOf|LuhDr~kk-uLY!b6-A-f{Jtd5qfQdt0XnE;eUFB?dxJ25fTEgp>s9k!bP_ox@N{}*I@S`t(Avhkh!!suj3R@4m}X;o|*_4n;lY&xwrERW`J*7nsMOuB_)aF$CebH2GkykZZ-JE;F~?8S*2g4JOY#Nbe*$6aA^y#1^T=N4A`o(Fz3TBn`K(h(UaJxv7o@UJi*cOlTwgF65JFutP7v4@8fWLvf`z{EwyzDxK!1Q6pvZ>5mFsh50AoE}C9H3rK}<_Twa)blCdx5WHatJwwcfccf5^LGSp4g*Ir5Ta{_tGm}%K1*OnCEa>FU`v44f@yX>&qd&bj02&SKSr0e|FMyG1;i!gh5&@LSgXZ>$zT%T@!xaw5eq+qDj5vg)grW!8k@P9IegF&Xj9x`^*63>Vl_&|eCPOOq(f(!hcP9B9xnZ+Fc?sUC?|K#?9MyEDtA#9`^W-|#ZOjNBebp~eKLt5*fEN-2xXulKNq^=<--w4K0Y>Y%W2Wo?|h=Q0!PRKqj+F340J4}<u@sa1Q8pNb2dh%ECo8m))8R$g;rR=yyG|J?t_VscOlYu+RFFPv)Lkz?UJd<XKZTo-H3+oQ8g}uSzdH5=Jb4^Ip4CQ_}N10oEh_y@B^T&otBN@lk~6d-%(fkNc?5(#9~iWu_zu@CuvTLXG&XL$~HsmZ^t~z{D-|i+P~VxPbuZ&C+{~m%Gyn)T2T;Dd>N!-SvP|UN-=T`)WZ*Gz`h2S2mr$uj!oQH1Aqc%Mo6}})W9F~w~KOw=KqCfChwcUQ{Fi5>~m0C@ae08SkSZzk%w1jpMl&{T(IN*Lc$*Z^Pj4$^`i#SCh>M#`vA>K8Ep)K-mbKpOtadx1*XYC9j2)}st;+w#5k}~OEnQ#1Q~j>pC)NpM5`M{vk|2>Lo^16V^_rR<IO#H2ARi-iMoIM;%d+^{v1U&?ezHf25Z)gh6d4xOIvmtfTMg&s6X$f#f*v<
qW6akz76fk@l2?h+XlR)3)9F@I0bOfpv8O4`bO~r;O<3SR(5-!(U_ZvCT26oo)fy~Q1>k=hP=GHaB@s=HVfBtwo~g7;h4E|-EOoC%~}DmG%JC&&xs<WC=3NM+P{^r+@IA%GIqI=rXuMR$5i7G#h#|%?iDlzs}jEPw*wo6!$34TxXA}17{zXsnhevI=HV%XywboKMfvdV1bUqI7xePguqwHAh(NTWhPdI$bH)un%lvu9%)yD`85KTVhHIjW^pvt&{$_Zpmm$b3M3Ho3XYGZWPp)ti_4fEuFIGDZuy^Z_?Kn%F2Un#`Z}S2@r0SJvdUFcBmJrMaslQAa0UlC2@O|mJy}LxhS5AMP68CPKM~bKk)-`VzpDhNUK3Ic=#MJj`=s{i2j1H}3Q`D+_sbh9$l<y?eO5|8Ts>|t*(gK@|ftkFMG~d;s)6C`d)Jl1z7%aLgBkz5%b$zfbm6GgoZ9_#g#FrH80*l8d)+(m>b4zWm=34{(ERyrTq#mG*WzlYw98kg|_`k6jz~8Y!el*A!ioo7bs0NYR8V><eCeS2U7wV11E!)Jv%5k+tQoN27&lU?gleZiK;?g@xaCx^h^4XuQ5vOcBPU5y~CUfNb<qUL4SI)A?LYH&9oxp1Ee{#iE%`CJ!G5Y0%#mz?Uaz+2$1ki~!rs-To`Eay}r)SJYIE@Z%G<?=UFUnkkoJ9r-?NqVDd@6Y|8#``%5g)~`$hy0Wd=tB0AQFiM$>O_uOa}#4ZL91EBYteePExf)?NGSzv|-x6#VXe1we{28L^5|KgkkN;8)>KQpn$s}1!4}E1@^fY=xm@~a8+vE7-V9>JINn$_50_QUs5g^D)L+Vodd@q!EDNpA$x&`;vY@iU0|IbBVfs#I(b%iiNdzC!DP8nCXfBR(SKrwMoqsf<ahJ$xIKOc{aTj4z2LW4zZ2KD#5-sC5JFgxLd?WB`GEhHkT5x5%jf5{w2ry+M>sJqJS`glTY~8XyxqAP-*J3hO9vOnl4)UCQF9hU+quj=
ewpz}IWVLdFz&`SV@jC6#;{c9OZt~JwalC7Y=2b`MP2~PJ<V6bZ~^*uo<z!F6tw5yKCVnCUW5s<irDXqnAACF7<_voXNv!mkgk&pSGQHq)y%jZ?{W1XCFw;-$3yJ08ymJkd57liE}>EIRi0`_V<4vXLv$}A6lr~#S3DOK_z!{T1^%^%WM>^McoZ(QZm~JDQUc9?MfD~m(WLf&v)!H9eF?m*7GxOOO-G_HhfF+BLsy0pX$Fmax1|3WH*oDXU?HpISpt=y{$$M+lbFOmKZdH>BR#iO%ui^XaDIwEVuSp#G<#GuqoK#Asc}K{pXqJFRymSk3D(rNJ(zHl`;3k5N_E{{uN+)pQNwLMifn5C_@gdIWN=K+nA$9pY*0>xhJDMzGU*<*M?53Bxnz!q8;LZV0ve_3glZmte@A3VS~c(iW&KM3=&Vw%4dq_o4j`_qNw%;==G=mbN1b)iYaV`miRdFP^;RaPvl9gf-w+8LyMW^i&Ou-JbdU{fFk#65TK%92O`fUYSdG9r9OCHn*6-jo9lRVB`%JKT<)Y^E>mq-YwK~Tap61y2CA`OgtxWoZqQ;C>@mXne`ctn_RoS<sJZ}*FTL{oqs_ISvZP)23<8lSMm+J>)763+ARfk8xg6s7e#m6Su83zm-LISdV(wuG~^0{GD^xxK-Wd~VIEKggzDa{nEf9eILDO9Su(7_)8&ENo-aoK;0mfLobk~$it%6ALEEH|X_vs;E(soA)opOy9yV^*w{*vwBkBnZ@<!x<fG^B(p68M({r`BwOC+rbX2d~za9Y}wNtq9qr(^o6wsoDGle)T(8|YE=ZHD6RfjCZjST1^<-mTfG2>v`AkHl)#nyw8$%}g9kW0F?&==FyEnmN=4&h#Db<(X~e<CheAW}T%|BH$^`4nRwp<fA<MDDo>8+ljn<8dt@(vyuMOvS3pPK$)iq(qu=G$qdzoWSIQw9#i-x6(<9do*|GS@8DH6Dizc_;AA#1N)NB;q<wf1fHbl0}Yo6sW0mEkE!
+cT?iBi{L-62dEp$Pgp11mfs@;$(V_oK@ryE!OoWP%vjTM(UNME0&`a=LLfPTZ+t>OF_nA=Mad$Ho6!Gds0OJ8a)3D#}`1iDbxb-jF9DTF?325Z0k<R4?qll$1zj({o+&@U%YnQ`S{bvH-Hv@{#bYhon9vK<`zCRm)cWhu;>+vs=t4XK^}Ix7~hcbgm6;KtnH>XJNm}fwU2+Vh%2(_Q$lq}n*SF;+htTOb3I^vkm#q>#QBD8S^R6Zs-u#4sY}eRRC*NV`BgM3HD`So=vOn$7TyHdP%4#^M}R%9R^r~0%D=wS!gf-<KI+3YeNBTD+u*fs(Z|HF8A|?_&8R>x4Dq`3GXHxns`%aaPd1Q4itjDDLR7R9N(#d#e1ZXsad?t}Q%_+?Ep7Ue5LibA;;(gi!?)_TU2pfHKW#PE(QX}j8plPh_acY%iG0-@{V$#g<EeD%FmTuy$gt7E#bip4dX-KE0a_jxW29vPV@{3PlUIks8C!S=#`?7m5KIVCs)j2P$|Unqol~WG#j7mvwMrmP3o?P!@Vt8t+RZb4OioCq`=LOhf?-D(L7*J05mTShv^2CR)|VyA^HwM|7K2*_Yo{fZQ*Rn7hN8BsCnt)beD+M&6xuoju<Dx$$R`tqA><wtE&;`U&X$g3oT|?N;q#MmH^A4yCPz-#X(SU|Z)*ekxg=>&j}Lg*{sDvBVL0HvyVd4}=B9VR@#*Puj;74Q2UFV4kPoIKyNx(W!ldSs;Xat9#+c4p<QHuyIa7tf+?-i=cMSeyM`&*G-tG}>mP-790{Nlo>hQMj7huRCjw?S)H}~f`${j}Cgv1wv=0a;Mc=BeP|40&9?zYHW&m3WaN0d4z2GeNl#5w{8s`F?Hp0sII=8%8ERNFa_E(5&gX%ou}b#QR}5?xodWyI}ND#>#L*M2Ab1O@7Uz^hObEU8+^f%(^|C`yBhP5VQ;nZ#yyw$1S}obq8Z1`J1gaZaAk;t1qe96%W`v@IzcKpO{5K&Lb#$&@q+MQ(XUG|GW6
80MZ@WC=X|x0ZMQsHptAOhT8>(yX5MqLIG7M_}&rpZk+Cgxx%m<>TZRqHH@$1*xvk=|fTBO->)4*1l6C`ti3Rv*$w!Bn8u4nofyRA{T;taX{>f@_%(|kPGvc4Uj55@Dfa?k7u?$wCIzM5FnQu51#%DPNk>@<xRjX=&=^WsKj6{pj=mftl*)`2eMINI43lF4Im(U#WDLDcxs|PzV5{HWY_n*sx5>|-`Q~ulufltk+qfok`B&g*YDqT%4@FpiMNmWz~R^2NakLvx0<eOa_|GJbui^bnB9p|=N;1L{Sx4g%+VMc?te3oN`1j&(D;J<#uqZyB@5(FC)lCm+f`+Ts8E1MjANMq&m)VElZWK+jEkCBa|Y}zEn~`(tLE=BUowfuHCgSgte7&xm+Wd<@R;#Ei(yk#IE*kKaN0$125aAe1!Jq7gA~?Mzrd4|{yS5hM`7%7BFM`6kVL$rZu~waNmwl&qBjhG$pjCX)7cgYnNDu_W-uXq0-9yK&`tCI7pM|#;ID60aJzi;+-bX+{e<W8;(?oEjODqtpX|E>2Uzr4mE!7IN1VpTlnYvDMLb+b0{Ya=Sdg*+h8UfthPUu4q};zk!bRFB9r2vY!KsZ^T0MrV!{rhqW@rRF1swqhak0!?JO2_7fV#ukw6xSMcXtsx69U?V4#l+y)@A={#@G|V&g+TEMiLoUQa`|ksrXL{BjpyWX6RF*=3Wn=+<8j%dzXT$JePcDBxL5g|CxmtW;!Br)MCeVeMV30ov{xKPhPWHyiIvLWR91>Y^lxrZo!DrV=diXjKK7Bwou_S(Pbc+<-FM!uDC=|o9ert)p+7Q-U(GK$r3XewPK|++dfMOro#nD4^(WvAngg?Siy1M77jJRn7W`1<ilEN=h0ixcNdV1WZZySo_`COQeQ)IL*t=#9#b$clG>9#pc3B2MSjCLo)k;<Dfr<rA2Md}sW*`?+85&rkou$R&(BpFFU)fts!~*D*L0jZRB}R!HQWU+PFncI+rlw97Kf%yydma9
%xCo_)dYsR#-_I2^jP!&@s<LV#=r=b#p4r+8o}?k7b;E#Y!kw2orZ*1W!b1wXJmUv{!5CsWmVlbA&wf%4yck}u*a8{%cDACHU@Gsrvi5$Y|vo_aCza?N5eJ1uJk2~gAx?);<>8aJDTq)nQXr&xEfIl?UJE<yO5#AVnuk!9}Aa<3X;I$j*k^JU(0wADEYQ-EgW7cGlkRqcIvBP*t{f|JpkxzuI_veE#^B04jp@tf)G9pn>5zX78&QNRXqM;uwR9FmNT)7#Yj$zl`?QTm`4wb{!?rp!&12t({m*$i#<Tb5ZV^WixI_lX<furNN*wsq2o_oNDJ2&*<qH2X1jA<b52;}(zlFq_~lWsb$ea4l*mf@F!n{FCdrjeZ7gnK6JG&D6$4AQC6x`+1sC(5ZdsO9iS0Sug6&<wTevg9gr-;M&Pe2%tz4m~fA}Qy>e^3@{1FVaH=a0wS>F)LL;_Y`u{)y<5U9f&Z!>=3UTHS;HAPD$3L^4H-%b=zGim=-XHtH?DKhW+kMv2e2r`^R1pN1cPd|%Qa#Tpf&Ip+)LcRMyeLngp?(}zvkw4Lqp&s~L^=4ekcPb<lI>$0ZQRWwOh;F(rj?Ogn_+DG$d((}|MPe~*<B${RVVvE*h}QxmkdY&TqZ;31O|q-eJjC)bEIHKAYI5q&y_JDslZQ{7_er@B4K)8bYAS^02wuD2kQ6wsqIpx0+Ku0c@`ef9;Nir|+>Zl-J2lT2pwY9u{hYc>D4za#vMvF~HcS^G&WxeN5@(jijsGy|q_$$K{DFh9!7RSC*3~<pfb6N;+s+-GWL;XIf^$!vNm<hp5*(!lj)W}`*0DCAva=4ik@$lYgf}pU)yPk@HOgYTk+rku#^3SQYf|5aU7KJU2mJxuLTFW1`;sebAyX6FAk^Q(KjvXX)2NJmGK{C;r*9KMWJKkZE~jqF6&8)j-Y`a#W0yC;IKwl+DQGZ-w#gnYUYB@(oOh7$J60hZGk{8TVgm_B9Y-rfC+D7paFiF|I`Q#k_TO@=
!07C!ae<YPr$nBQt!g7A!*fy-c`SHcQ8B7aUsjr2*SJ>^Ce!3%Nn`my4*TwTq<%u5T%&|Hl~52)pKF#oDr8ayK;-KzOR=#>rz@V97yG3`iL&(<mxGp@92ON?<ZYx15l%DoTAH@L7cT1SQm9TS$T3~7Bg#nU><M0H02r-?Gf3v)%oklnqn6J83J-+6Me4{cr)L|(AmRh9Dm4V+%Z8w30Z3|jyk?!MNi>=;XPP4O5`jkhppT>%f+!!>|LEly^7FOmlbdruu4rDLmEU@E<_DObbGzF0CmVd0dT`%e>lNOe2pokXEEUauU9xM13(A{c74~#o7>6zAp)_FU2N7kDEQM4pbYh4n%PkQrpQdW}BpzrAu7Hyq`f&Xkc`=#u|7Jxe3#?M==(+&W&3GVC;%{7S(XoK4EbkqFX)dYIVks0!YHsMsHPOR7zf$D=gkT(H^m#r^z4^uo4RB8#e+Q279x-C@J+acaoRV+a)@wY}Q-|&+uTxPEdtARaVo!537s1`%<}hCFTaAm^sS1G3DKNSv-H;s)3KW%?;+upd4qq>0jY9d882X2p->jkcM?YD9sB4W9?~Kyr#;Xh^KeL?X3tC?=K>}Z-+Jcg>;a9pHi3RMzihVT60$=GTPiYxi+))>WDAxKH!($g?fV^|L#cAIlIku-mLXsG%*yq#4M$rTAH5sAD+88Wer}IJ@J^2&mifJ)8f|-+XhiLLlazIEypB+8eXD;&wnp_;X<RTLJ{_(f0=<22Y-;E}bmyx<V(+AZl<cN@Dy&U8W^pqnJ%$YhNRVqX=wN9JG7};%db0R^uG$~7Lw)C#K!9BTCwN#3C5b^oB$+bBt&%UorTUzk*M-MC=(R4_gq@cHb(1$5wjnjWlm^U0)9vVUaagUZtDuVfxhwjkn>R2>Ze$RFn0ur!Rhv0c6IqkV2GN;{0r_@+uRRF1UpRupX({`neA~mk9h#u&TjXtE7-hgq+2O3Ar7Zpm?rEjYltd;SDz7WBgk_sdCyaEc;Wt>Ry2$u7K
7ceY6gkQiC(lq^YCrZ$-9<H_%l?6mXwS%W$kEvbChyNE`ZW<=>9HU8duwiMue;;fphh8u*p)}oaM%vzF4af2*H#Qgy#+1om{Io_vi;w}`e;8DY&f;iDy{uDyGCWu^!^7Z!#AJT?f@g4t`OSbkZ&P>j=6atL<e;MGlbQA5Aity3u$O03?WRflFZt9CQfJ!;a#!H2X+5T3p<;feIcQ6U+!7#pZ_azB!QTmW^RRRtYs>V2um?w8Fq!c12)A8CA+Qr1?CovP8awdb0*dcpQjv(N$CkZXfkxy;(0mwz29O#`u1*+nH6emRY{4^gPrg$jRE0N6)V6u;AxoA@9PGrPyr4i1dcA`h_$wJ$a!GD3JrZ}xc^;Z-G&Z#1K#t^tQXRcjpB6APTc0gkLt=JKEK)leY{u|D6g+9Mm;|<!z_e@`lcP2>?P!3;HcAg0vg?Vovt0B72EfE%MR<41sp0%Pue{=>#_Db@_6Vl#C;nn@Za4MqZR;>TbjM`~siS7Ma5glrF=eBCY=6G|UnaXpTkVU~eJ|}6NLGymRzqNUI*MKEs539e8G(dW2Zikn*Jh&_Uf{krJ~f22P-+A>9mhN2v;f4zrU^=cE{JFgt6&p66gkRy7KBTp&=Al)?PNWEj{B9Gh)9DscE@H>E+?Aen8oe&JW$fj-Yy6?mC#$Z#O$1-7v3W-f@33HX>tTc`?l2}j}lAJ4m=b9Q5|Q8VWz3wKma)EPt#X)BzIxihUnzDc|Q;}51A!jav|+@>DBbnFCb&#2Z9S(*Me}5Jv7uPB#b+sV)K6)ybKk8dl{G{pbqIyn7~mjs15%5MSm3v9+zn;TV<XaR+_EV{61E!U>dp}`6k+`j-}Avjb8DZH^@~JGA&zjPb9}--e1IctAGPs_t%n^o4Gd;29nMoc~Q$kFLKi<y*1%F-VBJV1CTFcj9I@xZ*`WnOa+szzLgY_>-Z#DtFbM1FV_c@PXskcpzy@XE@rX#qn)k626J>B0U@a<Nd%%&f)y>lgkaK71EeR6
40<=-f!{wfB-1^tu=peP4n700<%JqS))tmf+yQb%lQFnF@G}L#78XqQ#4zcvq<sX#==@@cAo<pvXsSqzkw1W9Jb&6aZ!fKzY#<Al=VM;mmZdJBllzy#$mxLb!m1`&T;dD;{;bjePXKlcpjCvfp*kJ#X$Pkm7Fwla-AVn|^f~#tm9lb`OQJ*}ZYH7+{<j}Uc#JBnWC$$n06#;t@XvRqkimwcRM(_w2ubo=C9Eowo>zoQ4w5B=hI4d_=Pf^;<(8X?aq-eT5&JVuwF+6{rL<>He3HqzTJw*z@n*f(QO7D@sEsH+18cFFW<c(^OX5zMB1)`3D3M##%1&-@DE_?v-l=YyQZ`dh`lw_RSnrBNg-SjwP_%4HcNTR`O8R>fM#2p24{PI>=UKf>=lf@C2(B#mW(r{z-*c8Pfd9XjG#=^Fb2W4$Jh)rS0RHVK0i)fXk=MYz_mlH((w`j&iw4k_?xBkL-YmX(fBlfRRYgsobgm5RJ(>Li7Ni3ML@Qoae2V-Y{Mx$uidZ}Lho_XW>TX{~E8kW?mzMOUqgk(5wKhxgr3F!BDi~BLtABDgtPv*@%d?xJqsdofSTq}i?;i%QAqmPI`?|@pB~_cqJvN(Y#wITq<fTQzLj5bc00aVFf=ocy_`Xe)zn|CMFTy2q7#BLMn^XlyqnND9y9jc!B^V~@rO5=G)RCh$=b53^h>^q4SXdwyOPoNbDPc+o3W#tOXB#S}Y+pi{#$VwT2@ELEXSE+u+BNnDyOAP18d>#u{J8fAQ)x}voaBpcw#<|az|?Xe?8)DkaxP+`bW1}HIi3Fb&be#4yh<jNhITZaYJe;k(qpjrqJ*06!VKu;c!&f3PGm>tdmx;TG7k;(Z~Ne-UF<VbL~mRF1PLR<__zOKG&slcJGw`lYwn0_HqW0?kSjc!8}zf%HfyYr_J6v4LU0Y~W|_7VGKh81<95xATHtteo}7&E7;8WlPF>YmpfZ#K(68rmRU*QpNTinjaC11`QJm$H(v{9hgPNRWYh&M;
+Nz=D!Q%iG&27)f_@`M<rC$R375dB8hZ?LCK#3IcP;p9vVmnrU{WTguE>^~J{i7WQ*cH22gb9$3Ju^CYvt=d$yYY`$xgPBzz<!MR?S6!94!UeJq3dpTz0bp`QF;&(MNEg&uu4;3J4g>aqBx*tWM${jG9BPF1mza-zt2Fh;BW@y_R@4N*J#<?8=`WTdW_J`fE6rXn0b5}7@eGByq-daa%Q!XncFl7FxV7;8wQ3it45G*;GZ`qS{)EYre{4~o9Bwjsv=Dnn}1u<VWW95z2Lx4P$Rf<qw4*m3_N^`a5M8fws8=8^<40)>>}(UBzGT=Ur0xe2Ov82NhXSV1acx8*V2pL68XUhP3x>C`g$$nNkY)zGK*M2gT{qzE9;K>xB0`*XMeY?#(iWV#qOvU$<o<QcmT^PW7dR*5Axrgv_8@@IET~0=t41>jz<WeRnhcK0a8uJt*O#VICZK3IT7#K1kQff5-;}veK72C0zJEWmX!DYK|l5cF>zb@<j`Ui`4gTgXW#S=p=^IUX`>2o_nK-A|8w}{NN}`zC%e5MNU-EM9b7s%f3-nf{PqDFuCdHTy)c4W0N0?*h#FsMkxInUHH3*JeS}!#jw^oGs$^zd!9V!eqDZh0BmyuX)rX;A2mryT6}KfJ&hvHSw9#`!JIr?XchDg{Kx;)K^Lon<dJFdaj<o)N)T6G$*Yj#hNO<-h<JPf|#PJONpZ5CrcwB)>;8|uFfm<7ZF=;Ft*-7b`afe}Gn2)sFj%@r)v3g8eKZX*`5|0<MTz3(5EONOP$Y6}`IuY=`>6)q$tf7<mXjiX2+lol_jqXdaQK9{l>2tv*5cPdBGs4Zo&lcB_iUGM!jpgBN8N%@we8;8Y6EfCXAU~_G<e4`emn?7-ctZm9D|o?sT72EQckJf={q+yO_^=h0t=pV?)5&Ys&xR&vnfT9^e#FmsQ=n!XmpZ`Jqf3`|a?gHiSySpC60X-m=>NO#DJC}9+K*JvZg5}6yp~E|T161P--&3&MIZ09tdrl-
L3DrTJJh&7@6H&EUJrMXXA)8|(bU|(^2d~DsCKaZVyqf!LX;ALkv!kK*;J{tkU^ifd+wWuZ)6g%u$&ThTRl0n1|7^TfBzm@1hO2q<)zui`anI_CFzyp@^S}#M<SnaHk?0HuQ|dda$}Q;VDX<LNJ5};5EhrUW&6%DXHi#%na0#!!GEmMyJ;+eERz%nQF#@A;|hml_tDc7=&LgoDB)vI%-$8BW`G-p*MRZ9()p-u#w}fXjuMLM&&iwK2_*qKlTX&DuOJWT-w3o?|6+RFhw=@XGOM!FCeiI6IBIJ^vbk3^M5_`xF;toQlC>@qImBw$T5U|`Y#lL9McKaM-IZpnhlK5-u0wDve7#PEmh)%-hH7D6Z=#!(TeP2M#Vr+aIxuDiCNwsIQoH$G!M2XD$K8aU%9kax<K%LXAIxq$oF0rhzGmR?AJyZ-)O<$GBE*KL6_)Z7Opc0KW7cjVHR#*Q^E<z-1vYcstyPJ6O|Z1wo94y<POcYI(r;EHr0g<5-6cuK-tN9E&rx(opRQfp)vwV7gN*ECa{LAUKZFGB&(GZf75$<wRr-xP{*MTi6ms%5X;Xc;9xG5oV>!H{f$*(B{)OdWv;l<}6`uYN!jjD6rx46_={GOg%IF14`!uVb)sf0ha8F2%j7%s|V<70#HKDH+e8>h_%^S%+)+XJ?#q+<O(|y2vexuOyq|c*jiSq_^=D#?6!%Q|6^~om{!<M2bRpI(r51SH%g9}Q7_L{bK{!uI=+0tXEWsFu%@t&hC;4gZ-1GaK4VuE~*Q7L@|5M$Oiy1=f)vURo)0EX!%%4y6*Z!M-DsoB=gwEeF(nVq(uC7Tp~5+YN&7KjMjdB>Q%t56FxwLDNKSOa5eNPqh4)com0)vagos#{@pmk6jk8#@T>B8wh1_N_ts9UI;<hzT(RS3RLO*34N;kCvP9E4SiLyIdie0Gao#fkOy1e17~`>JKQ5(aU4Nz>b<_KGUF(5{GPeG^5QDwB>X#xD}ge*~)63A^iVYOumx=F!cZ7
(H5p!m8^MD5DACRY7Qf2-+$J(9x1RoW4esWfGs5@rpZ;)StAQZpD&Pq3^TV&sc2D8=;9UJvdngq0XauRWr^{0V*ytQKQxLQL;N@Dhr|wq3_`+e@<WT|+m$WFBv7ZzR|BP@8I}~C$LSaf&3rzuZ3Z<Pp&=jD--F+6?}9@TK4wkEA|(3sOVap41}dc{h&#JFus+BnWK|9#aTWBUk>e}?53XpI$8&Wt)gy<jfjX+()G0qV8L|J(4j7h8(v6B=J0kcq>n3X?h>HWbkb%nC3!t_L3&Gs`+wGUP14`oX+m>X={+fq}R{g;}>q6k;0knS@`48BO>-$Dtc0~Wf4vq?_x1~^G67IUp<P-jQ!s+%5dxJg7K)@R{bzLcD5X^w%(@0s=Q}JPICmR4HQf&{Z^VR0N72N9g?J#lC0<5i<T&9w<GC&EaDCE(S*;(fAEWkx5^!8h<xubGE-nv%8sFTe-u!6fPMC8vB+hVap<peDVGm@C(JwxFyb$*S8M`p&^5y?<L4c|97VWd6#>sD!lC$gF+^sVg-%;&qZHzldTvT6<e_M*zxeEX!<{}0Pa;Li>7A4hD6WgDHHv>$0LXQwgLcVqpqoqCML_p^m>S;pxz94~(vxzM6`N3%lYl#F5Dqif4el-~}S=vEO@5oTaaT%PVD0K)9z!9g5X0X=+(UudtC4SktuMj{fn=xC*^=he2U5%~@`s3_)RSbu25GbMz0@{%!O?FQ^GlT2r_8EO1vY{=j0h-WNI6Vv=<sp3Q}QF3b~TiX)L)z0<OMEq0hq3Z-iq89Y~6Mdi>h$3dNKN#$OrzeDg*jOT~?h$_M{@Nkp3y8_`5MIq#8}1hC?H5RmsIyM%G(k`)mV~gJm-}4dHsZ6pMxMm^81q>tOz30g+IiXHJN*uWK8b}AOnysf_`+(O`R`KBzt2U%l}YN5ghi18qk}QLB>w?-rKVhRWYL!$h$<E2RkC0vm_KxxH(r7UeDlaZ3QBO(LSJ!sX644C#;5RJ3=m{w<4;k$<wIji
qul(<m)7V3<$q8fl$gK9Q{QK#KN-dpm`<Pr<1Q?761uxW&{q>>ulVBQi7<|Q_fuMx*;^qL^!+8qfA3yyqvnx0Ee=1T{#H{SMi0`s$Q^VlZ|>^!x<Hrh%tiR<D&YDbKPp)bFtdi?`hWwsOM2ZC2{vQtnVyf^yuNf3qe6V#aS2JL(H!R1$mygAM*FsYLU_P&-1|1@18GPaMvykm!0M*W-WrIO+(ZVCEph6Eg7m22$t75P-81iImZQrxgD^u{w~Ob9lct||#!nm)FkpNe9sv+qv_-@%!@qC)898nx7MALs;is*kFJKdjx`G3lL8n!Q*>zG(*&)V#U*+y8N=W!S63r%9e<dkpcW|_e3^@LKI+e{*6RPFsE5Erfu~c6`<0%|s##Xb*@~4>-l-pfSBuuXO5Nrkf7q(w%f3#Jm_;=s*D5{c|@Q^t!t}i3f?ZO?e%oHe5*j^q~B6wxixj%4%L-8Qnd2R{@`^i+tOEAeoTR&&<e20F-hZ(aLPM6x!f_nKR$CstW>%oLcFTlL(J_k89m}t*(={`l;K6~7c=(KW1yB@TnZ_l-Vhc^y*i?z7S!m_}MHh7~0q2X(uKQ?-@x7hdw3mZnux|x)CBaxgZ;Vxj3peM<f4GDmX*De9Lrw8k^|Dgp^GE8JG!szQ2l>7Hy%gS*W<j)hkeeYw8d7dfc3M3e&o5{egEA4wy-Jk6DnY^~5tzqO4V1(rcJ)Wf3a=e`1XGcO)fKt{mHzo7j9A*LG8~x;ADl|uwEFN@M9qL1`zX9ms4u(B&5LVX_m(m^GwKv1q<4~Q|ziNZByhd(R;80ktseYD&X_z3V$80*SDp<N(PK1PkC<pB2+tBLcl4l_QUU7=4q|xzX!In0d)ocPFM{BW3ZXP=OYeL=4V>I<IBVa~-1FpZNI*!Dq4{@_@mYS`@CT~7pc~CQqs<l_Crgf(0`7n1>HD2*#v$)dBMf|gHS&*5EUY&I8J*`?4%u)=;AAM`BPOODrCF&)Y;+;WhV!Xq$i?Lb^T*ps(
?JG^h9sZ$3mwhhE(4BZwc_7iS58eypRezudLB(6`H~MLp*a*9s7(b!@l8mbouF$)FvuY-5&>weOzR6%WD8?dkbc%~a>?suYl2iY#QPE%xxEEKhNfT`lk~Rqu+9HCb%kv}`x@UCO#)tULRxlt2YzG1+)xvTXgMgF+YFf;))J6t#XHe8aLz;$ft@PgEMxd!Q4<n5&1{f;_(z~*ui5uztRQ(@OqObab&v)M9;VHB0Yy}$dLei7Z6`FCbSvy!P_f~<o9?y&8uyh8cC`7Az`6pjSnPT)Z5F*!KbT(UuUGP+wDm}3aM9IItc*;~j*QuI=MmjV#_HC$TCQ65s!IggFxR$#Ou;JcmqTbwY+LgqpDuUvonfp7NF$6$IArbc1-yD`287U!N-;3ez+D^k~t6O==30`l(!O!5vxMJME`RwHAtRK|;Q}n_oflS^mXu9T6sBNf((n63lMh$|@T&YYZj?4mu^x1VU%|a`%4{QTyicfBDI`yrO5XlH%FfWFoH}wD&Q|mea`$;N7Awq9160n6<eMHvsfPGpSdTI6`T1=i>|GQN)O?W?vYClJ5IQ1m{6w>|}N~Lj$c*=m&+B2INLUGuqeSBaQWW4uJGN%V}FN90NjN*pQuik^^3M22T<?)oF8zppLBEQ*jdQv<k$Cd&2S=SP<HgAmd5`T9de{u-)YP*tD2KYJKA!p9sIlXI!SCB%UlFOoierFM8>OS%ON^3rD7B0dn-91;wnf>PJB68oq+*q4+8+#SJp)1VvkvY@(#RYH-=-8xi!#dOg{@>sq0b$0q1^u0(cRQ%vYo2=P!~`0Kyv1^lOVV25DD|R5X5dL2PuOWfEn5(rH!^VGji0nJ_Clabr@1Hp(~?OU=Z4aj_@LynuX&Vw6t<8Ssr3WBsRI$rk5-b3^p-Z0LoAN@3|ceYMQw`G&~RH@y+;v0!KxQ&?m+-ytUB~wA3U?0xHN5y4<nh;sZ89Qx#KhYW}}&M^sl%>ZpMnBfA}@mIIKY?)hv&+=QM6{(&1~>
J^3)D20pL7C+bv%LS&J<N8ag*3~coGq1ZYFBMgb(<fSzKYG29xCC6}Y50Rta9&fEqX0QsV_&{=f9l5Z~%=^?w-JQz*Kj7&T0F1nZS!?NzeL5NDZ)}VWY^-E<z3v5(yS=_@ucCTslt&*(OmRT$+h6E~gY^YyAC}1Z@5(Q73^7sX7l?KV5^>LX%^6w202Aw<_ITG&9<HGhMd6Ky@(>Dxt^F2CRZwmejz9N~yFY89xc9oAaVl0<P7b3RIaZn|F3?;$zvw`o`4&@+KqKKcY~&kSqX_(b_bW)a`u%eY)zWpDVfDW8hT~6~($3PeuAk$N;bzP4u=O!958_qp<T}{PLY{f~&)HVxjPt&ylBL7)pO`qD0F0Qc8h?Q-jVO}G3~1V4_HjFvn7Da)@~IHnKDKacC}IXz{NjCuzv1Vh+P>i0Y?QEAtQH7aH+&ieZ?Ws9H8&TwcerMQR6ux#3U}-0j=JI>o?jfV4_Y^P_1h&8!RS7t4*s@M?A3aGsGUHU@OgbR)ZOHCzVaS9w0=RWY?VP-($kmyJyy(cGJh;={+DC@;fh{~t7x`WnoJmR@@<Vi{;3gcUR<|Utkjexx@!>{g_kdw-0sE|x7cwAuT4bG@nKPM)-1u9k3vIV$$Ba_?}FbQSCFQ|Bq7ho{orHmOi8xb$oJ8ZwK#@;1--|=nhy0s$ia0r6A+TKwdH{@_xMS}i6^-~6yhJc362Yr=GL2&L(Bz#O6^FQ$tdRx3987ST3NNaBT(w@)>5R(?MUpJM29%Hb>SJ;z=s$6u$;O=-7d*x@JD{qodL#%_#A|ouDN|m@S`Pidu&YT&ubL7b=KwMsY{|@RhQN}Q?OzlgAamoyiQYxjc2TzO1zfb;^X!3l6!1liH%)|bLlO@m}gbt6E8vH>w@(Usd9qU3OXAjrJ6pw{%U5+#sIrFqA0{c^)TNUe}X(~tO<l<5Rwo6$y}7W7CAFJFdZL9(v?iuB04kV@&1sT2jWVK>IH7WsLU3HA_IF#1(zgghf|fE!8dAo
65F(_o6uryZf<7Eg`8J2vbwt&m)YLq$~jCE1?LYKMV@74DCLP8UWc~<96(-3tW6^|ldGpU@Gp=}@{8Ql<+CH$?Rk)vK{x0XZg2aCS&V?5vv#sSpB27ZF22l565#pNpkyED0W0X>9<OcP>ruTgY^<a=vDvd%;T0@Axr;i+O_J5u_Us^c(`E*r0dfjbDH67h1b$4S0qk$3@AVJ6JRlGe*V*8N)HWRJsX|bejVn_=TDT79peYdT0c*9;G)p3EfR&Ui1Tt;L_%Nl1hb&f_rKvU~4*bFxBB8Us|7OeJ_)N`-Lq+37@APE4EoddD7>I+&;{$Z=>Cva8hZla4yCj^&Q626{DpbHb?sw}0TF}aXGg{CHB1D2}d+zVZO7_)BN}XS<+#gqW^^6-+!k`so#>7wUHU?xkFVYm-bbzFENN2#hs!xk0Vg32K0It*5bC#8hjc$;KN4SlK6PVOM?b156$a$d=pY9S&p%WW6|IPHB#&+kM(@(t<uMO{QCn^m7afW~T+&@Wfzm3b|v$JylJ;7h0IRKewRL1cw@imCgOw^iU?BVnAbRcL(mK+MT+Wcviy*SK6?J<B73tK-o?tCU}sR+%o!|L&io<$Y6NGF^)M4%cCa$&}rb=m1SjE5)VF&mwqcA9RghBv|eDSfiy37Z>H?p>7mI-wyhAI%vR&KefN9eg!xxTObEWpBIJah|~YSuS$V+o^0pOt!y5W|rc%_w+<G1htkw+=9Zt3$A2y-WOSWT#L()bfmPxlvqR^ketc5oZY0zjO3G?9NOTtg9eCJioX?Xpb|w`>G^diHiwyQIAa9e6>lMdVq8YaWN7{U%}fyy?y<55TaC~=!bn<m1S!t3{;czXoT!Wsy<(jmuhjCII_axJcJO!=n}vkjNV+fa5B;j#nT^%V@}!3qZr~MbOstzdEK~ccxCy@#-Gqvpg*8i@$0WZ@+rSA{0gRoFpGoz;l%nz`m2zr2@WCe1Nmij9%8Z*>US-Z9L)1Xr`qv;~*(D%YbI{zvW56t@
L~Ad>GUG^b?iox>tWCK`%q%;`dYi1>C>%O3cx%oG_Ox#jtUyB!ox34iFc?&=%J?3P!t4W{+Bkkc9ge=V2w5~^!jg&UHa#PQzGkwgfS=$U@s=p%#);=zcMV1*EC|R}X@^R6z-(2RxI$EoQp}rQUo;uT8l0V0c+*_OzsdKum@ysm-~^bBKm7Ocmx`lTM)%ROt7-D8)n)?4NVb;prk~}DB6<4*cB0QzFK+9wpYp<Q&B;Y+$n6rU6X@_v^i(>u4%K*Ic$6e-OI3{!s}n;jfOY5f)O4sp*ox%v3s^!s^f_M*9n9|xbX<u#3d_~wYA3~&qK==3H5%fKsY9*0E~R}Z0b(MFIT>sS<wd#UAsc}k;H=PwfFi3HgR!tP095Igpi?QW)eZVtCQ6N#vo64F$={+|{}#C-K3TUK*RtT!I}T%qfj;;&sqKn7Mvecy6}h<lcUQTokjCfKh`PNmWBsWEhE&UH$s=X=GF22okm|t*gv-QdhR~*sc4hdMd<kR0GgLWx->_iSNRZoP2jitNWU$tkPQSS$;$mM8>E*kld)s(hd7YA}x1$I7fpKr>S;($e6?sTVToBBO%#`@q3?g<eHs4HZzQy|&Ii~%i^r<S9IZJJ{(a8Bvbu+5a&a`tSC7H^;lJr{NMPp-PhZeH-b}GKDAH1j4+FdgLPDX-9kF1HC<g#c1<wwy0>-$jwTP7wXrG>$7HRyX{1K{btlW4val4Zs+qDuE~szW?Mxt19YKvoEwUJUoLcUaQw|5-bl5r&k0lv||OH$p_jA_-nE$KWW$C~(+PaOBxI!k8}o-w=DiK+ES{Y%L2WtVr}*cApFJ(}f<MC5>LvaL);E&!hQw6&$Xn>*s|#aR$KjPg6euYk`eXRZUNN*^sLc$e2$mD2Dqn=lOM?68)LY5)4Z7)on*z1ph4GK}B)7br`wgWH<9q*~gx1gSWK;ldqYI#)lux9(iH3#QMpew$oqjbWqT<A|L$d6r`zxcHo=q4!rub{fuU>LA2c7Qa<cUiZ;1u
Z7<C8K9=@f?p)f_i5hBRQ<|<1q?PJdAwn+W6`Wc6yVr3?Y|s|h{Gc=TgB`QzcE+vN3CyeE?Cv&Q78~MxE)SS;r`~}oRBawFbH2HaEr>fq;4ZTP6eH86DDqK8n>7Z3qE}ZQ;bM!#BjQMG{M}Gnh9b=FN5%-xdwE#T<tjmKZYbHyxZg66$o4%>tM{l0MV=;MDS@tR&EoXCokB?Y@YE81Lg@=FrFV>J@xj8~Zf8fMD<M&3-AV!4&bU12Q`en;`wkCh!mQNoi0_<5-A+z=EwlLfo-f-T-b|JBSBEwD9=8|HX-Gf@M7Ys?FS6OvzvOJfY5C!hdrC}d`LQ~N%;;F(4lZEssBvBs-htVQul`#`NS%<PYQ-Jt5nFN=hP2aDE-QgjSD;Ks;`=r7i$Z}3wPTa@T#B*$%&oovgn>|<^#4osaRA#{2x^+h^iu<XxdtYn^+5WZ(i&(ZKIIw)x(lykkP3c<eXH$Cg!GUeRRO7&;y>J{$OEuES4O)Jx-Uq~@mWn$T%)7+r~wS5t^EK>kErILwP1zafOI(L9eEV<*I5K+bYQxTdtBxwJ@==fjkt=(hnJjm15zQP@8>MG5CQ$**2P<Qq19DF4kANEL?5;oDU!f`zb<Vsg-HHSgKGfFAK2WCQ0Gh-(SN(~)j0I-_sNgb42TCE$KhS6q^6suJ7@QSQHXO8-;=lahmQ2+Icotps9Y*PR51-UzZupY3jrh}2!&ts0yunZoM+m`(t{nvsH=x=Y%Ij{;I$Se)pGE>mXHOzP(??W0)G?Nc=Iv#B4L_fCY>S_WCDPran3R`*#Ech!ik%yxzHfXz@iy2Tv(({ECbBb#|finm*HKmmI)cTWNGh>xt3HlE>?Y$^LhG+TdOxD**7k4iJ?djWP`og&NBklD;!~r84SVJslNXXrK=uGvDd}i7^h>;?qa@lGe~gbzmT7f5SKRj;eUun1T}n*V&6v^GkCWIU+~Q4dc6;P<G1Q3B74w%JuUl^!(q@NCL3c+RmkFv8KMPbF+byX
ix#2@^JSbIyXl_-eitR!8YxK}0>gZkgS)HL5I2y!y81!@uaNCYrGW?hi72df?phy0)x^UDf{&XfQUXk!M<-OhW#>H7NaB)+_b7fOqG97C#Ney7FA5XTrRYGudo<vG%oYEF5ZPrybwh7ExSjm-N}Y<1LZw}>>Z6tL@yG-v`a1<&;caP$)&BCp2d`O!eL>dRO6nkJVMJ5SNpIaM2i3LvS#-=o<sS8OkKJ^9w{6_C&-CP3lZ2?<3>wGfn3Ld-Nwt5Ve8}#hYA)e<Wx(@djhi~3HqS-6r_6-@Ph7yisDw4-cVX+L+>^z_P%3-phEUI?(+;kNG4e%j{>u#~3g55!Te_XF=C4xT?=arGfbO&7L>d?`Qi<ktLW`8TSM)|Ku~5NC#6O;(11{k{TAFY9)i3Qx1ZS&$Twe)lJy@o~tb~K%&swXIsvb2$NE<gloFA{i5Wj>W_HzxwBz(L|&Q^zK)JZ+Q(<6XsAsfiYZKWtaVYZl|@&%&_^L0Rzw;eh-|4S7;w<33kEW7$7K-2!}U&>t#sK{~8%^Ce%PDmjJnK6)q&HJ!A6}hDI9%gBdug7?%dI^YPCmaRMuE>G&YRL|N3G97a5_L8?(456Zg|OF-iIyv*!BM+6re7L`x~-rROMNiz*J{afTf%)Ns6Ka299qlAM{E~m2)P^6>D?*Rr704<{UiEp+0T!mDMHm&Q~m9xQknCeY0t_xDMPM6qf8NC2_I$(Y{edWtF?YSLJk7!hglyA;qrTiONW=Vc3S)hRLG(KF>Daoj`n)v-}uImX=S67uLPd8<^`z+`!Adui#OSdb0G&K7crmq(VZ{@&j^5T(aBdT%*(;K4o928>$|5dk{vDJkS~d*<%uaZgY^%%yL9)-&QjB7T&Nfzl;rId$eds3RUr1^tDjoY>14#EWyh>zaa^G7P9W<KgD<>+6(aX)vc7}Lu)=dUB6IgEF*{>d?N7slPE4^r)(TM^=$H$Lc82xATO^oUAcb*;wMiV^)0TvFvhWtd85udM`yv?2
GKR!Lj2tON?^dH~rNqvJ2zBIb9Fn`+E{@9WLu&lo3&#p&q<!IS6+8{6@!}hja2}{)Xm>!nA%f4S_gc?r4HFVBeijYxGzEk|oOJoIrL$}J<E~@TRgO*sM#zjS)=;PUrT7#3swwK+@5DMwz~v4y1yV>15mIS;ZcPEHBCN!upM9WaHfYXW>M1n)6I;djTUKzRlErP;hWMu~_Yw%vZQS(MEVOi<s1F`vJ4p|ZOAl_%9mcqNG1`u2-ZMI3vurx5?e(D|d>+n&dYiAw6^`>Cz5R!D@i0+<7&^6!hp6R(f*Fb~1!p{T01=zD)0!e~?ReG1g1O+s3I)hKuq4q@K++2mmdgfay%8<`Jor9^3)3KME1gsh|6i3(HRMl$`hrpgZGdR-zBoh4`DW>l9B^@$4_je5?k~b<O))Z$A$k1BdKNm(+e~K1Km=Uwm@y}@0_G0r1<Dok<S4~3Q2<<l!)#F~Ke=MJgp{Kgq%F6`jVn4oDXgA~?qSw(#=V~!SK|t_Hw8Cb=a%<Sg3}+rIlE_+LIqPymZ{eoU14cm9Qc<9Ei=(whj);PPi1mM)8Y3#ZH%j%q}A~rOAzPmM?7%WoX_2;h}Pd5d7MpazC)JyRz)rM$3k!0!l>n!ZylkfmHwD<y%97^>iNAPX<iaMN4lAnI5^07sg%d9)^J7anj8meo@S#G=cS56Lhei7NHio0jVG_6wMVg#cA`HqVKohb!osUTUvmA0+6;%;U|vEUqt2ZaKi%_I>f+)wboNI?a^Y{FWU^YX4e!&~!lHkgkoC!TEa-xakb10szOEq?ZB#MjUrw}7jX!7wGr0``V&N-=1A;}Fx(EcFk4x|DQGE40)%YGRa{fzBiTn^3z$aIb8xcGv*rcudUJOu?k+O}-pLu7s?B1|DiE3{{)5hL3C(ebf)_qE=K(0WuA5htbS#K$M+)cgY9@5C_@Xlp_oOA;1B=r7((he>s81b-q4L&e~DI2AaROVLJfjd{X<uC7WPH{XiaiV$`rgSc+(evvt4)DFA
am!-@23mZFkzyCoE8I^V&u<=aEDnTD@5D6>Iy)L8CT<&+GpEoLNSoV!1~3s2S@!_2&VqJD3MC?`{&pWxHhsO5!s{{X&I_GV;F>u;-E3ouq9pA|3pC=omf~q`*tE&=pV(2r3JJ^Ue_T-ik&O3yho0h?tVMDwTSz@Iq16wZ%9!MD_}W5<RJAUw4xT$5ik==Q(t%p@qnpvjkfS^$MLnG7zq{opAUJQxWE7QNFcc3di{Bd({vmi1x|eQjk)~c#vNe)*H-XbBA*+bIYM5|5@+p+-a_IyR{?)nG{ler*-Zj9Y!e-Q%UCF-j7SqbzQb><2m!7$uHiZ?raQm5{FGYeVF88UbjvPffIhYfWI`@QN?(FhlyR=sbSROl>miyYk-7X2_SSd2I0~J=HYX)2P#Zz$HT;0RFi3Gxi^ZMNmKc1RLw2?^MfknZ(v>qh`3fUee+W(b;(g*6dTkfHPlWo|AhHGF)B*PX-Do&xno=>`ni|CP{1CC7uy~P*3GKNcnd)&;oxYl<m1obYm*qBUD;bS-7yPgCvJb;^QRW&>m?m~|p@;^3xgodabn4PFMz4~H|kM%MrjG$N($xO}+Dy6i_=y>@((@j`OO^k6hp&#slQexlhUV#A=JQbdwm0%5vy=0{@#Qi0#bHcWzvC3^tF=Ob)dgdw-z7)ZS!mab)_R!j<sC3|vfWezFv9%gpWv+UPQ_R8BlHBF-jJhwzJpt0!ByW0Aw|V8`{_+dL_(@4pe+{1DLHBAj*x2_T>5`K!!79iPSB#d_HtbLi(hNoI0Os*S+dgrGJQvAS-uxBbW@Dro@<h@Sfc!nfu}v~15;id^Z7}?Rm-h=D)NqIUH*!ITGDI*Zlh<!6(Nqt(AVEDY2=PwO?skgp;OJHRea4q{rBVWq2SVl)mEKzb@9v4%Zf$jYNC1R3;k9enT~8lc_Xz)@MpwQ{L(IkRuwB)~uqiWb9l<;56VS>1@s!G>d!I-2R#>!3x3OYP*@GfVf;s=v_h#FDfs=Zyd1oo#2<({V
P21{}4jjzaT{g}vhXr2c1FnEk%(9+`t@;bvh2N$HBj5j^JjFOLk#4_73?Q~Prm}~KnT}i>oC>QB6)R&O^vQ^Bz7PD1%kEOtqt9IuX4TJas{Wen&0$kt+<zzsI^;Hx)FFE3DQ*DU$h2BCs%7=`p4Lq?UC|<2GbNK>!g=OUM~jF{RP7}n8dQbrIkG=UTY-(tKN2}H49Wmp{En#Fn$=kQj0)5(m&dGRC{k%N-9~ohTkT;dl_Q2O<P<o%82A~zQN~Gr0l{zES&?G_n4*$jdZf5~HJx|2c_^J=>oNFDt0Rc%HlX=Yvc+UE7rAyp5F<eBeMyF6keX450g??)FrJ-5zjNI3c{BotCcnfjzRBe);@CQ+R*BO#RcZQgdq9Rsj&w>Ukbr=1ItwrVLm`0Ri&^(e2YqPDf8P|`{csE2WZKAW2()H2saFaPh`-_Qb+4IDS;(R2os`IXj;zW8;ev@IfO~Q|8+|7^;itBfBQCg$V~(}bb;10WK{HG%MON~u4;5F3tCVvsHH3O&`but^*1>#nHOL48nvyjVpp{RH;8DHU5JfW3=gO!h&1PV3ATp148EVcPRS(<H$PDKnoOmmK*wCGr4H~=(*j#XT$yEx?TaXvj24n8wu-Q>C13_-gKdfxGi$9?Es(df4$VzL~-OF1xPF4QF;BoSqJv+ECZ%42HF3l06sT(W<Oi^}HFdFKe+%z_pMif((yyck&IRRQmfzqX=gDW;p@K{)+#Uu>M3#QvH^3Vl|>6n^l@d~Wzn6@Cy<)l>e17L{^yz|<-kH=N>Y)*yFr%HD9J2QpIEPg>0k&dn5XNMtP=F=GHxiBzMY%vU459zW%t~zS6=<q?5NMW$ntvrvBw`eJNAQqfxJ448^t;c-q@Yhqy)S;w=HM+HY#%9;ywO+7jV^JfSzMswDoLwZ>n8axcJ~#50@lwm|GS?SU6B>p$YxO%I?h$*~E~%+Sq@b0}%&Xdr3dz1&Qy%vGnJud$&Wr&V*M<_*`H4EScIGnV$JgGC2;|Oi
h8b!i@}D7OL-7Jr8jgiq%b~irF;VNtfd|f#n0cXXi{X*5?->g4ej^7m9Ij@#od*CgDUcweP>+}{gehSA3YEOIIV5$;uk%905AQEMAi%K!bhB#3=FdE40GN!~3dD^$p=Q`z_JWAbkOw)8TIPYPdz%FJuYTqW<SA<`^lTqUP}38mm@)PfbH79{38!iqn<_8WACnovB?lhYJ8hu{WUD;rLAI!SDn@_LvZ7~mMp%0h#m0|7>qDOfyQG2cyA5MRazH!y8cV#NFoXF{RG@xT86-b!dW%cC_L|C7Wn8BDCnb6?g%9-|i&f#5)zU%4xM49?B(M#$C|YPaRePWpq9`@`)Fs~GxMA@6g@{lFcdJGTLQnC_lNKZ>{_r5E#L3uLbR7Po<4+ITVCs{hV<F+dfivhdsB$gQR_eP%V-@^8cL_$Y&)&HCDj0jL06x9T46Umh-k!)G#rS!G_Xr{66dMaBqugCJ1^}S#d+?9A?myj@r^Vd_(*-6~A-Y<=1*(0{p~>BAJ&Dy`=rvPgj?s^@P6+Ce0NEeaw(Goq&oc<|a0Q)yRtV`{VATtPPex{4##Q=jc5b?Kaf6~t&#I2%JiAnlKN4oq?wCw6O>V?cA%ok4BF4?^xnvIE!7GN2YU!S|Ma9&zXKm?U$_^fuq;+@=fS$xT=*6V}@}wiQBm4pT3<<QDt?=y^B>wBj@aKE+aqQ?qDO+5CEJSxQWfc)aTAV_J_9iggQc826PqRBxOemnqh&a(S6qm{@A_P}jCMpY9ff!&1W2I=X`&WcWC{YbV{_-acy4OIw=WK_Y{rKUp4`QUrglv5ZVRoy<>)0uQfh&N9Exb(ye1i>e{^3P+q^>1CYrrSs!+|%=zBns_(Z`PF1mVV*oj4j(wf7&s@hgWO%m76#42WqKlZB0p_mv1oJRgWXG@G(Iht5YyXpPaN^-sEXfJZ)mAAeO-yk33?H4#OPJR3URl)0d`4TO6Fga6g4LX~RCBjlRokrT=Uwh{)8dAwayQ4#(-k{k;=_nO`e
_fk8y&GbO76PRfUN*Q1j%|Wg`#=)TBX?Fo7y57bP{vGWl^ShhxRJTLkrE(pdGC4o*4?{%b4&WguSK&mjvs_aQV?S>zQf*b5)BN$l!OE(kL{-vnCc2<hsk*c?-Ep3qX@wMiv1vuHoLpqh%a<dd55vUMBL>ryx1<oSH5JDZ$2cO{M#yyd;PPUEW>6~A`6xc@ID&sfL6Dmd6Ckg%({iUV?|#1KkckAzR6Sp|!dhAjwT^vg%!$G~4OCIN%+$p^a8tuUBw}FX_S^77hZ*D3iXkSK^oqp<IinN5TB!;GS_h@-_J`wSV2QuQQUp*d_<uK3z3oFGX&Yt3RXf+lWb$y4$g*iDb=&KR2{;DP5(+I^5Bf}Pf>bg*!#KD;RxB@0rBbc0ApJ5_KB@+9;A}l3>%tetNRJP;y<bJsEJU4>uFuEzq)pxzK#-0eVY8oawAlpvTs*?rdO8qxYiSq%j0|ukj0Pbr40iz^N+AqK-PkTd+N$$hLd2eBP(}~M{gd@<nH{{Cr=GnmeAH~`>;3k_Z4F5dC<xx{a8<-vv1N@A_kV60$Jk;|yu)lU%YNyTv<r|)51{=DOp-r+uN7<;wM^V>5rkzcca_D`!ET)C7TT^av=5+}iy}H78_XGF!#Ex~xzyK@)vn!Pi+VQgJbmQd&60GBXxX{fhar8W0$6cM0zdWNg%VgWuteW;!?M3IL1FNs0N8|2r3sd4{q5vs_d^J>J#wk2%9xhiXNlm`j_UNAOzX9X9!w(1QKt7<%=2WlVyH4x>v+fy%}|F3lc8>o(Gc!QVWi#Udc;;<(p{oE@GIwNaObS^feb-~4;&_YQt_3~R5br^4$L-m4O6I(8TwGO6m(SFCY_Qr{*6=$o#Lv9)`h@Z2MI6-omm)O)S2a3o>lH{k$7b(lH<MLEv}aU@tA$4=-TLyn)q47t<3y&C>4uVw@3+>51LQmbEC}S`23!w^G>>1!OoIPSqh9fIAP*7uW=tz`m~Yu(9YdtHOE3kWXWtKfCb9K2K?mGp0tiE
`NYHv*@C4rRbAD2a(AX8r<8<!{dFC%i3Hpm_5MT&oheL^)9Sa;q{+;<D<THyT4KtLZIv~ysq?<GXNI16l|_N>A&+N>NmZvk51ljCXFPDWK1%(|(~`<w5A?HuEgnqLSL}zy*UO?Mq<+f#({GV3&`*Q2-T1rET%6DM|M&i_x|7bfBkg(W=0VT1&I{=hO2~KwJRmJ~uDJGfQnU)ekmO|QRV4!=D-gk2wgbCiAi6>RIKp;YIcBQjNLOO#m31Dw08-uy9XE-Vd8PIh!~iHJr1?=GIRq2E+(X}0(l%v}t-t}B9%WJep)bUAetBGTSA?|2EFoq9KBodQ@$csYe~1XV4tgia(;pO-Jf=oT;dHop?R<<t!$INKP6zoPq*Scn20%ji#niQjV5yRn)~A{_N}bkdz(#CT_V>#v+Mgr&v2J?Y6;iv2;YFOhzm`2`L>#V9$_vR2f}#%xe>`kId69IJ%?l1KP>nAN_Y^^jAjIV`MP9~(45{O-b#Psh(RmM59MsH`sprk)!{ZE_^6H}21TuvdYgs-+!OnZ@N)GXnTKr~^a{3}=%>N#}LOE5}B20GdLgW=k>z$RoBbmmt85BgK=7RO*=o4=AKwHj9i+hR$eR9F`WkotZJt!(vl(En0@zxF@zAYyT8IGaV(6iB~tWa4AryUpLjAQSwM<OKdpKIwcX#Xuw`U4Fe&RNlZu_FPeb$wE`=I6^=&e^FafMw}`E192Ku=GWxr~i@MQ#&cxv$+F?3y1^9VdC%Q;%<-*6uML{7C4v<@|<*n$S2+dj3LT0BB6RIopr5-k%X_+Hu~)TL7W;zIU|A~3_WOu7Ixk0Jo~lxB(Eg12#~Mtd;_Y+(zB_DZ0^I3gFILYVBwsjxqEJ^M)9#pOoD;3IfXF0g>W$^%VDzrsC7N2A@0d9``Kz}i_+Wk^}Do>wF=K|>L<-ExbAkXU9f4y-2JCE(0;i%+`h@5O^eCoIB$8r{dz%sTVFVupLpCNz1<qd1UcjOGu3~}h{uV5#fx2ZxtPD=
cRj1UCuLu|6@9CW1RV#=O*PyDw;(~ft1>ac#jtC6sgk@^Iv*u4$30;PevBH&NtsCXM&#y%f%~1EL0>VRPzTCigH&c=+|hwY?8Rb`Eo`z(PPo%RwcHL*4_BgNn*CH8TWMC-Ij|dt*yp_ovk!Br;@Ex;3Th}l8+I}0OZb_*h&Kz88&o*2!ae|XRXEoWZj>L@E1-OwK%gPHjKNKj1qnEv2&0a<DYqXhBYE@r+Ow6F977nb#?$r~AU|lhh?a86N?&INQf*`oOAkA5vf{p#P4S+D+<{}NTPN}MeoCj-(7lQ-3OD|_2ZU(RC*sEd_1vBp5n8}u9lft%%-c$;qXz2KWL1-P6Pxr4GWIeTSpef=Xc`#u*&pa=HH7%@i;~BYP#Wrlsv(r$N&5L7sDA?vpsyYdpAXg!jr?oYB4XIR1$<COiCqd+KO$~JgsFTGFP&ej-!8eal`K63fdRLb8`2Dz2jS{;4c9pJgw8%P;m}THa~kczT0A<#kN~(yf%?jJVxWEZ4-G3=c{JVi=DXTR>cV$U?}@jPYbKO6!nppKF|uPp=kh(>7}}Xv-EoR}43n6aGE|8&D!;nXf*qlD-d<O>Xm%L0vauNvL6blzzFd(aF$l5z^uyEXFP+8+u1*_$Mg14p83s>H9Sz!jHIxH`Jpsbob!2~c@K94%K`;h+TMDkk?(F5b)KH5|6;f?I&{(_945KZoS3<6l7|VmvRVFgATfvW0b-&=9+Xue8!<+7$gavA>IMuvhS2B1M?Lqq5tBz_Vt!07fozYKXi=bb_ADryOuql~CJ%s(L+BT*yHn0tNEGD~99Cqgq1R&k&)eP9<_UcW$kUJ6q9tzyr&58mJiP<|9{TRPu!3{#*yf89_pVy!+J@<^~t|e;-tM^U~w~(3>LoXAPqic#PDk~yMC@qTKI*dpNK}Jix=eLg1NO?oIC3)`nA5@e;%sN>w$Id$?IHV#U4vQ2>h_r^?l6FX8IY}(^AQQ>{nVOWQ{au|kzWZK}!0W>ULJ+lFB(GRx
mf_sxW$SI))(eHSg7cS3sYOp)0XdoS;fIL1KHt!<3h($L#Z;@>bywlfDS6-Ge?^G@IW4;Qi<C==GVBX(aJz`kUb2sIqtr|dynO-R(5XN{o(M6KNjC=H3AY!))Io``33l8FB944$n1kjU_KYuz$p1}V`h|C^JoCL!+*>CU8IaQ>ua9dJ?RO=H-T!{UlpX3w(7VU^2m~Un?Ba2FC8Xk*x#NdzVLTT5xI^u4GD7$AwXF8zL`yEaSkM){5?{pmSeIqh3;z;BqUVX1B{M&bx7WjWkPSa8CBXq^g`-&SJNYsa5Sa`bL7|lT7lcmA$R$Zr^@X-$RH*zBil2pwG^~2*69-XeDJ!va=X+13zwwx&B}01B!Dtb}6K{ka9M$g<34{knd0~i%HGp*2X7Zg0m;at8;${JbmN!}_S$*1C3DmJJj?Ko}Rc(G9VU`dD)th3ZfV}RzYt@7`5rv2&i{`OMcP{DrrdSu6*|?nlXj#qsM*p#V(|O%|jw1o-xZVQ3p=aUF`)(FXu)}8l4=aq_=UeP=An|!knQ~p7mWKB5cx5KwVp&Or$ti*XBFK)X?2@6r7)L>bkc%%SPMuFE_!`xyav0FgBl^@7BS`%2Fru}#Ai(Kzpoa{QDufC=&kbt)LxXLqE{5}rPU-L(wkjCWj-U!Bf=)#^lU(f!6NQ=^_+rLh=M1(C*XO!O=7PFWs?ttzSOA4XVdNa|*@;xOS5NNS9NK1gTI+DVZq+#^FM~-{W7TltJxS1-*LUj(<UMPXF>}CGhEaz*EbLK?i$blPl9ZHYo{uc8wKdl8f=PG_tNgvIZW7Hu_OcwQjp8h!z@M_Q+s{9=NjBNlb@n|BB^A+Xc5v?lxIZO~o@~$!lGXMBrhosYN(I1eKQic)READ+-v;`^ec7#2^6UR*>x`Ib&)Ck{&<;k#WnB2*u6Us#@Y5@l3Wm|O?1>w(xNr@gfo!wPBwn04P>Hb%5!`r=p|JsJEXSx2PA>t}sdL6rs*ZbkT{0RvEmWYEWod<RD(P^7
9Mv{!+6`31HnTHOd1KMT<%&&9ibg-@ln`1Kg%A7fCH*C#QC=<#LI7BsVxK%Pdcw`ur3!$R`m~sWwcR-4b6<hd9i}xHRbFk!lGqMeawQJTdEw6qStIx!LWD2q$`T4=D~?yu!H=oo_NZw~x$}+RZHc~A!-UYlwK6p<I|WEN03bKWb4(>aa?(W5xePCy<$@8q4m@xl)D*Od%&a`M7DQ@;RTYw=R4sl;U&8!L(2%5(!+adT=S9pH?74Vh7rG1mcz5bOCi=7x%HcV-_Lur8<7&5WZ=(s>>h-XZA6kw*^xh&|4#|3%4p(0M_{8Igf(C%Fsw~sj5ELhUk70Eq;G*G{oTpw@@a8s%*^`=L(U;@rzW$paY2VQaOP9~-d@do4>@rsC`y1|qow6mSq5%PubFw^Pg98B0?t1{9K4;~czNp$0(ZIy}w~O{^OGH8F5{_3)^PU4BJwQNv(bHt+%NqrtaU#7#2|!s&;=R$o4ZMb)1!B3Z^{neSRdNOr1yYZ5xfDxY_HB;{P5JxIr$bM0p^5mw)RDLn^Q?lUH|f?54bYnY0a8Rg$x%Mx)-_HzEBG>>&BZ~eGixhhvq-Tbl%QH@a`ljk`KXK3rOxHGZ^fL}Q}yJc$xFtcYJ1&2Yli;7SBp}W?D>QRYhtBGT>T5j|4pQVtfZeVlN>pXm|$f};zoZyI=9IP#X74;Wb)SvrxG2jmoB86AY#Mg(f$FbR^gS3a9?6#PEV3~38idLdiHsF47xe8!$O=+cekNAm~l%@h}e=Xs_25m#z*V?*8T=|OIEG3^cYr0$Evqyh$ErHRt1zEi8cV~3<?)=oH}go6|I!07X;u4&~&#|9Y25DJKg2dvw>q)2G_oJbJ-+6YNUq7tzdpv8;85+V|WiX565#%DP~s_L6ZHMb$7CTEAJna>BFvSh~YD;+qT|IprO_yqprO%)a>w89sLl{7xs#TvD?9~56VOg-Jh0|xLnpQeRuu&+Scbf_g?Goh@2sCTO5A5lVQ8ne@sl}`5d)T1THvT
bau`|uT5rf(=<U?1?H9XLU3trJ#_86ih)?~;jGs6Q}gG6G*Hm-oCO@LdiWWQbyA$`m1n2?ZwNK>9c>s1o7Z#*?Sw3^oV#HDHB1UgPfiE+JD|*6)whTU{>}Hws`S$y6>o!(?*uAl^2>McOjbq900roJULn>_W-6B}lZMo#>KoGe+r{vy7nDd$S%LXys5bYq<(`DpyNqUZ(nf_q=SZDCb0tNPnG(zG%e`4W+{+Mnj6lj}S>H;O;Budy=hBnm+wSamXhFn<pPp8&CG3KXr}U{q<{n$kNsbwXZ+tNZ)U}%T%Hxr}3Q&m0%y36{uxjEWAK}+@d90iAl2$c%@0HDmxG-Y~g>dWx6ol^Ed6bmfO5060u&P{CY_)V8KUSh*D$W|M9Rqp3Qpfi^4@J{vdB0CI*|T<pGK>YzzPn%#vzRYEW?vjXekA+}K~~6e|NjdqJ9g{!9bRYzM8tTD4`BUXR#_2fQjVO=o=_4k^3KmRM0fnXGl+U<rO(Kt?LiKThU8t<5X`h0tcP1YO&DerRPz&J$^z^r%?a(09Bj-jmx|_mIyhTJw)Hw>i>4DH_TYpQB@J9uyPx`2E&ozlwp1lnF|(;H9>!xo;!C2{^B$wB45&n3{M;93Rl3kI*>-a#Lwqf0^1LI`DB2|Ph5qBKF6hZdOh)s8WI~BCx*Tfo1_r0AN**<KO?v4!PM<??Fg6FWIQe$tux(cGQn;27If)x#0MxL#FurNS$X*IyE4do^y^SK!YwC2e?G(yg{pmdUHQe%Zpzb$WQ$7Uati<Vm+wV)pu$|kjCsQ6T|B#UX*wrqTkOVhvloS&f3rEK}EP|W$Rhhu6geQ|Sp>Di*B9oe<$EKjqovwrQa-CB1raFLoth%Ivh}7cr%MHM!fY%NH;+`QqWQorB-P#3c?T7*%tiBWIV(j<TKbtTO*ihR^_R5xddu>Rz1hHX08B)NO5kG{ip?hxdVgd|$$3!P>*+6oh|2H&(4Lp(<RDq+EU->)Y?G0u!StHDt7W2$U0nNGz
=a)qG`q0W{kFO-WmIO8<je(||LiFuxuID=|?v|m{+v%}Tu04QrF=kmM!*f$h8V}FPBh#(dgQJDGCAHdgPvTR6PI?$1KRgNMQh2<kpHHY0m=$QELME+w;?((wpHuKz_JWb4V@AWIDv^$)JadNF2oG)}{&?cNtN(H8!Taaqk^e9Vg)IX~RP_8eW2OX7SGWe2b8#-b=dzTM`+r=X2L(}pB_~>(Y_b!LdEnUUsMPk>B-i!vo1)>l*`2oDQ#6$9o>T$C3&M~B9~n?%%a@ROs^7@WlzYUIYeaczKX`vSD^oENZmZ|uskMvAjRRwYlFdbh9!USa1?FH|VDk-LWi_cC^+1O*gWF9}4y^f`Vb|PSS$}wtOe>O%5~JeU>lj4h!_RW<KXl6&{{BMWfAN%4(%D=kS*mfeh=Px?(NC#pBrWGo4Zm)|QBy=MvdQM&YP^%&fiDb`uGPx)CT=veNd#&zZ(H`wjs%OnH`%Ye45NsbGr=pyFWt8YyuOEEWczYKV59hGb{=Yt2c*}sI-j|{;^0Eu>#%41H{5Lijf>0E!{ZlDw-ozAi;a+pU8<hRpkM<W226Z1!fM4&jr1ukyt70?UlaUCBH1_(AourV|D}+{7bD5);>H~u6ax?$p5F;xK9oQq!8<W(=HL@eXGKv~Fn&ORecU0ovxerDs7O$H&sPc<ECU4u!go869^c?8v7z5m2r}E5eQU=jf7mWDqeaeqkG1V00m3rWWO&qaYDE{7d$0`F0LJQ}Ao)C5G2Gldx8(Ec`3O^;LvVN+Dey3968)&S=Zs<SFaP>9Vt2XY>EJQ7;M1S7GS2quM-O%U-5t3pPgg_Z{spTC!fA?Fsr$0|8ub|h3lTBInT&e5yYky0$i1I!wbJ0=ia1TA9s1@}D_EGsHLA(xmh5Q%ZV{1F8*Q{2xOA{nGY`xhm6;@8>lC{+HaZ7e^i98saMff`?m!dlNX%qhjtUxNB`3Pu$nQX=F!7%<U8U}W1|=RGT=x#%hJnY2x8@`Oib!Cm&(;at
p@Wrw4w&2I$aNzkBBUCj7OBP|G_B$bIOpr!#>jzc@giH3g6lEwtKrYtEY@zvYJ#@i=VZ`u%Ou6Ll;$7+$+ptf#;Wb-qq}{Xs;>l3IyAjR3j<`-9%ktRs2Nbiqf%%}eDpxe!c{M|JX-SJfp2kvfV^oKrD15$yL=3>)#Fay$ZwiM&(+Y{cjlz&f!(jKK*q!HQGEHeZIc^f8iCUfc^Ns&N;w;LnBBF<B#pp(Z~Am{RvCnb+hiQ{2L}YV_MK3pCn8TlBZm)ww4PkEFqg)_D~Wl+YKcHXvD0B-L6d*@V;6DBejVM#zI`$r%<sOHyXO?CUI5*$BGWrx$cZu|w)be3mETrHd?2F;N0qN&(VlD_jKDwCw=_DnB>7d7_#T+*@$W*kA*h6+ba2_cde1GIj8l0_mX5MLSB6e$?J9mw(42PTmWLvD%L$`e24SD`=ybDpA`t+Y1$nIXN&6RX&f%k78RMGt8zQqqPTkRMgdc+@{F5>9T&Mevs|HH{5s|?;zF^(y4$%>YRjot|!)T-Em;-IC=3dOO9g`knRj@!)DZbVI3SFn8i<xL_jr4P_%6;}1bY7r}W}pmDCrk_Qd<LLNTr6=yM5F>t05wgQrFAB?112AdpaAl(mu<M!QWeX3${%Nweep1~Tc7uOf0mK-X|rgywa)tUUWY3@Rpp>Tw-~WTA_5ivCp1_5`g~{;0;lI1oq2X`Y}j|%1?;67V~8o#JcKt&YsP=v|C=9{c|E%Bo<H>(Apu-*?VMH*TG5+qzYte*?FAA9)&S}U6wj5oz@&i@{Tl1f%GZKUHGiV@lxDouwSQhfg&8G&?EbupoF2Y1#0UNgR3XuvJ7p?-2ARehUF+)jYY3byOI{RK{pgK>uoFK04S4ZO!*~P#x%=%%+EmY#k1r4p$f^JJG10bGNP<9zWG{8$)1ae7oZEi9-fMQ1jPW#bT#FXk18My5;Z{(&lXgz)M;T-6i#YU%0#@~Mfc`eFr|Z0hv(r4{6QFO=^l@ssqhaiZDsZ~8c&eSF
*+@yopWka)iht##ax)+*I3vuOJ6JQaY#<+zrGEOXN`P4<KVyQzni2sH)tIy7mIg^?cL=TsJ`zBl6)`OD_`x5((9EOFt&GDw`7=E_Ky}=kwfRh@V+Mzfi(B3dCC*(8N)}wf+SjJ+By;NYqD?@jmv}BH-Lh5ABM0mFmjS}z3qTq6jhY?R_T5X1eQE^SPKJM=MRO$%K|7MYQxO~&DdiE}tCHl@mbSm6!%?=iSJ94&zQ!EBJa$(3%6hLv*JESo<T7)4m)c8sGytb*lgB@mmR=0Ut9&j;rEn9!H-R{(gM3m)wU@m2HtaOGPl3FKT(nAn$vx1U&Z>M4I&Tr0IRa%p&@w46D2}P%G<2@2%D8iV#meq_)P9)g$e0ldp$@mFplVfXvShfi>DHDt*6I<4HC{`2MD9WZ0?S-QK{s(e;Sj=_t+VK(8h$}D248O4<bH62nX-<!>7#@m-7r)-FcWIoJ>V6LA$U~({NBXg<U0l^^~~0{8jN4e-AyNIL$=G7U}i^#dWoq0^oLg^ipWzL3M3V?0uuwmTeI&Af;5-_y;r{I0Px!X2mCI_5o*W=bmzC$wQl;D6wX2_k5-&6+}p>$5$KAL4QqG(y5!X#A-4fRk(pu8LO6I#q=Iae910UN+$f4qnoPrVO#H~(ZL9@9$gzmULAu>*JyNA&Rl_wba^CIFWg4a~&waQr+X`4U>Vyz_bAYik!`5{h@?^YoN7|1%O63|4Mh*kPvy+U~>LZ9yDY8WQ%OYlAj(f-^mH0ekPY_Q(<2p&xc}w!r3bgOBn8(y{lF{+|D<#O=Y)TD~;v_p@un?#AH_}LS@ed@PCSf$_`7kSBoFH)%d%BQgXdFqCh8nk2U#LQoVm6SI6N0AmA8bT*ebm-Mi`Ab6doNG6c$0n`)tJJ%yiF`;TR$)fYo+<*l*io&KMIB5EXE+J1>#smGVBb)h#Uh{3^fAP^PO=Pn(o<LoXZYWVo0C>gL%kl{g0`Xos?EgNby{Kzjd4QE+HsMgo=ETs=9#0gVtCC
|A2Asut_&7{r_V;6_!?+ttHM%<>tdiy#!<d3p7h!4`e*F`c33)2W-a0qe)Ynqi{|k#a!RmP<F2!b}m(hW)uNKe97i-(>-n6)EB3^t`~knvh5y?SOLO+C`+!*hMQifi_CT6tbYM1Z_yw0J9?00t`aAqH-3z=M8`+soukaU<&Xnm1irW-ae?CJ6t+c#drcLz|58hk7taC^&%`T5%5btFR1b>iNd4?}kr^NM@E!0x``n!Wd5U2HmMX4tF&cE#)BU&ed3*dm!02b%q#Qd{y1c@lln=Kaxj0;K-iC3Efkyso3OoerG;Jq4wV-fF)_%cLT@}*CnxG<dg9gIFlRn$puGVdWq1?UH(fN~!bFjg#&T^Mf6T4m`rt4n4Rz2)!aqPo^toXIuZE%0duli~QrrcU!6e5HrY>Hzcn?8uuGfJkoGY5a#UH!u<*b5K=arE#q@u1DpPpV~W&tM2i%$MMsL(0LGnsdbag*5q>@!2h)XC*)(s|sA^=~{0iQA+phDG)dS!6DEgC7kuDy?**)0(qcbh~RtxTfp8iW`ew;dXz|`mIyJuKh#L})vKV(?MjdAughGuZsUhvIbJ+S_^h375V~l6=Lj|M>y>;lDEvf}G-SRo)G($4UMH-<BbZ)isU$SKa-N`m+<9{^szus7#=rI`#ezo`l*yhAe$U)PE-J?|!0`W%nX{~9y3czzh5clJ{pR~S8wH_(u;stYee^NqH5Rb6f!*7TSz<~a5`a$l;i^5z_D?Or61Dk?t?f8+uHalfD6K^ppROKidxaf|NS=ESrh^W(@oCvwdJBVO)tEn4`d_}}=iWy#C#Hh#YQHQ6v<1rU$Xv}8_S7i#KR(jLpn84NCGMqSG5OO6%@EQwwc1~xE+%_4Az8bdA*^k=Gdh=lTE2e+Sil^6-AMMM*aE4+t9X3|or9^amErZ;jLNFf^q@~62DEJDw-^v#>kQ+J&qp@{u#2oMWx%O3EMo7o<bFNsJEj{^aBWzqI)d$mt15&oDP)$c7x)F(7rRZ&
XKAXBA?#+-c|6+BhE+dVn7w%<^>QQD=})pI;Q{x^2BjC365SJ20$rlMgEKHwio}5ZgAHzaMSGvE9DDD8=GToBe`-jJzHSSHzN$=TcuZQ4b5c;^M`~|<rlICaNIRxWgBL2>?Q%BoZCvqW2@b?lDQ!bdFK>Yj{I1^t#<y|Bm@TfAW{T5Xs9Ws$g2d)G^Tzf<4fc%OIHS@LP~ch_g0dP98h14-w8Fy@=4`-DP(|;&7B%n1^Ng6Yzx|UvO8w`o-zKobu534e|CGX_eea+izb4*V8&hxel!uw+am$8s#Td_U&Wq+1lB4>WhxtSMx@mii*y`~6rQlhLKFa>eNaYRy4p`if5%ZQz{V?ogl!Mw|300^6P^zrgMtkB4I~s$gQi>_@e4l-S=XcwqC8Vq7v#(C(eNJU&ZkVK~TmUpskFdm4o*Nvy!sNzN;iMJj7W^g51|qH6A_A!;DnT<7BGn#8MILzUI9YZYdT}!)`f%-7=H?+ssm#*DPI8&W2dJzAKKe9VOJW0g-io3e=oL<YpC(Ig9dz$$l;xI!dC~R=u{$F^s8V_)k@F>kvtCQ&lBllIk`K?4Wl{Y7#Xs|QQc6yAr)@TDG#eGk>J_)j;}fuz7VP{nI-%SvJz*+P7w@S@?_~omngUZ=<GPAhML$0dT44Fp`%i8$Y!X&7R>Zd0g4q8K08AU_F!QtM`B=&EPeGt=f7r1Eyyh%QZjviT1xg>-C?$%0w-0U$BRJ(0#7GALZ7&9vnR6ISod566Kxfv&`f(tMfZJ2v>Y1W$O0sysyG>HWrz<g49Ap-W%=j$~Y?7~YeCA_}2nSnRid^bj?&G!)Nw@-V?FHV*7$;=O8eh@xkjs);pJ0&hv1CXH89QkQntpA$$ag(~0O~jI8gJn1beurxlBYhszwyFOt3;pQQn@+x%Pe>viOacFg?^q;cyjaEuh3#iuj{{nVCtP3vOE$0N4gJSEgte<qmDDsZ{|V;427*udQlFym=Z{)<QjHlmz&gkE#H%WJ?9Vsi{WX<
7r2y$<4yBPklJ9p#RwyIAanK%*Xjtruz^!{i(JlSmV5k`AVx(_kIbd*^+9WFoedapZ0g#}m<>h;kkvk)y**HS_)(Aup;|Q>WX~<?Ls5aQaeW2P)qqG^S;Qu1mL%#grtojNk%8|-#$RlR4$5C}Ok%Q1KDApX5Dw{-?7)IRQ&E9u?jMxL|KvR}=Ae^5%iS)i7;W<yMuJ%s4s4PO;>po1A2vU7=TU@n4s@txEzM;l19|sG!qjB>gxe2eXI2y)QK&r|bBQ*}>3r4glerCx+1jtm;%}nt9EJ|@bn6O32|&~<3Ybbdx}X8eMR_tE)BL0w-2c<F@?)kg!KPqAK2VEA4a1Z*-1=cEf|a+Tqpr0^2)_isNh_HeeaQU*8057kWRgvNz;R209byX06&xpQWcMpy5h4azJx$KB@}>~4Y<=8oT{y7W&iZfMMzE>J7C}!b<Pm3yWCj_0j546tfK-=|^MGq24;BqFPP<e#m*tI)SB1w7>__sYLp~*`C5BTo2_Njl0h);AaMDoc(DsT;t{6`u0N)$EC}*t_>Q((>Kb}RT+DO<VvU_pz=4u**@6_+|LHV4~6T9cVMOu(iKn4Vb`TH5wQ7R}|>*=4P&+w>69?7qKhdt8EJJ0wF@AYg-5tJEFNKWfb3;|I6P}vA_RKem;W4@`$BRA_>rph`AKGJ%2u}w`kKa>W{CBPl@aXrIWm>FREkwtn)-sf6gGfYbtts0dxZtZF?+KvU0mO2%EbPSxzRrX{fY9a8b+K+;S2|>{7+ub=iX<1J&zZ4-|MT0GbsLb1Nec3-mq5G*rqDp-7<;&eC{*#&<DwTY#X#=Z6qHB+r1%elVnh5_W%8T&<LF@zXN0kU;-w)KM{v+}1Yg|!PePP{(sYWl8V91w3j`I1|L!~XIKvk7%NLA=7@r#9Dkrg{f^R+<mgdv+y#1{d9N$~}797h{1uB+`Y)&ca7ZKM*<jNF)0gPX-}Rh$GvvDBmEYV9Pf2sbm^c&>lc63cZbJZVW7C^Zl8*aj}k
o<<EwEQO~|q8|PE|2BV8#S!QviHN~QDLzTopy*@MyyfF_Ld1EX;J)feVB!5rutc4JURmgjG)Mh%r=!?bjhvN?O{X4>J&$IXnX{yd=&)zP?)d3*Kp-^*zvgqg=5#-$oK*c}c{jE<oy|8ZkMFE1veE9uL77<NNKqJX9Dkt$9Pc%ybK#7;D#l7gYI{@D<j_Jx+Ck5Kt2f#t9!P;7V=2PYQLV@<GxPuEdqyAsnH(9N?-i?Uz|@;kX8&MFX{?X(t=<&+a_3q*NZh}dC5xQzo9plf8KIh<v1U^6VSo;u<$x?SH_*B!V9wIGNk>H=)z4j>1@-B<!)uGdbv*9rdIQ<1)L~bZ`m!Jy8-nW?mO0<Z1@wdXkvw!lx*^c%ea}L*By1A@qu<}GgKj2B?wtT}-1BT|CESxyBK5Mw4Q{^YCdv<9vP*4fb>5@#4TslvGnP=#f~DbIG1$+J9=PJTYQXnMW-HH+3ia(6@jwJezV-+)jIcBYbh+$x&DNX_n*@P^bk_QZ!SY>U9%JYH-;z+zBf+0l%~Je*2(Jqp%`*G>M3IN09w8=s%8p0?UTHTWxVNvKWDt<Jx^@pgXrDZ9lRcDkdv<=6(j98PDgyh{Pvm(8b)*OTEkJvC#EhkDYRqL6$TG2UE9>sv@(-sAeLb?ZLKN;0yB7=Lf&~VX8WsxaVg+IeTW6_I3oLel7=*sCbxnTQyF38agVHc(@p;|09>$CKUOckIx_5GGg;v4s@*~kmo@d-Wnuoh8ex+Ft3dJpiQyf1g&T;Wj(v(5{PILu<JgGn_Q6Yxt^(3F<>(UG;pP=#S-=(P-8u(drn#;SQgGEBMHz`O-4$+y^ARL06`>vKofi>yE=rl50%-OxfX&d(YoYF}Bn4#zXY|_PzQ)Rb_kW|{y<{Q|*(@bt}^3=o7jefVvT-xAO4)2A)UID(=i^w5rFQ~H@)fEqoii$uog_`BflWk?NwavnmlOZD?DQA$BUutbbCArCLxwU&L*k6?DMGi;Rg%%UTuEtHe4-4?R
PUcClrVPR68yoBqKmngJKx~K6G$u0F^)T$56-M{B)!Rllg*xZ*H<!y*mwQGU?W2t+vHoVbcU>nL2~Io2M<j*fk^#N;Xa^^4M1@}7iEt99qp-wCH+RE)RwFO~NYFK8CUGk+StK8f!TiqC_YVT*Fo$MWq(zu^-M!oI0gwlxOtiHXT{+QCWUk3N=9puPTa^*Q9ng-LaEj8oob#8^5PAWz4n3yZ)3*>ciwseZD}0pXD0+y&OtwFM9%s@E1}w%YST*CoO>&f^-cm)9sf{+T^E5qyPO}u?I^eqo@$Hr2KLJw1U?4O*JEi{nm<=CQ_gYfc@z6-D74O(VNm5ts-1|UfVym7gm_sAQ71B`nE~zLPgfD<{p+zA0VcaF!z5ny>|A9NStWv#w^77*@sC}_n0IyaH^n5Og3>6Kc(~6v0G*~JAH&FwezbyX(az`sHyp`>3Iz`BFe}#3{q`|v%0_oc3{LzUkG>Nw9b7~uu!#)GmB1(#LEki(9J(sa<;hVB3p%8mcp%83X@>U7f&BTAgvEbob%x$<%)YF>bqH~F~r6G;ytB1GSbbBb)QjvFJ|AP?OpeiZkpEA^*?1yfT<24>(0R$UvLv@2&KRxELIeZaTHG3LGKCi0nk&?u;)6StZOYDD<1sm~AvB}1D_{*@}F;An;2%8Afs7Jbs<tBqH*m3G#gpY^x2B8juT)rQZYy`4{LtU3S=+rgL+>BH5=lkaR!X=Vt<s*xSJ}fcUqNF|fO%N|XAR>j97wY$k6r3egS*9c~_ae{NF-owf-oyY-Ohxz_(vr8h^!!mVzwvHR>&`D}*_N%h%lf_0;gzQ#J+Y>KO@(zNHvsw`8oIMQ@@Tbz_ZdY8l65i&>=akc6%2$7-S_}RiSnut&i)*{i|IAi#9Z3Zl=AyGWi1ao4Vye19ZDI}?BzbZ^b$^|M#?^%b;*ED(+iy;qZKd7pZ<JrYi>3@);@!}xdKvPn?h14s;#dY(n==PAaBwJD2@q`XGUVE7N0sPIo$jP=AxMS(Kn1w
;6v(bu}SAX)M|El6Fc>YLDh}L-do1MgdDze-tXx?KNm|~QY9|Y#q)T-R?mB+{ENkmI?zCAfkotOwSfc?Lmc`J7T+NS%__RzwQ`qK%->7m;ojkY7W!kd{@O`e46`P6)UxC<@G*cV31lHrSX{!y-`+439e<|zx`H~Q!jXiVpjjmI7A70qA6KYFHna*nzZ#!-+p@QSqV{t}ixSbG!d;d7OP)R7ybFV&PG_FFQLLin3M8pwA5ebBxi*G8Gh*SC59R(TA=LSBVp)USWRHpkX{VI_@rQ}*JalBT=da6<AsoBImms24q5ND{!KWxIJc4N3udkhdn_Cv|p^x=3I0K))_pZy9%JM-kd{tn9EjhVWFS(Gi@y&sZYrlsRXTsU2E2K05FzJ_ki=xbd@f%m(8zY}w_0wyj>OkhI)dtWGgA^lq{IjWJARkMxvrJTnlo#7<uS$gvH2^!VfymMJ1|1RX&BL~@pjR4HYctnU&_lFeJBiA)FU7_ULkD<B_C0c>Xb&jVrjOl43rvI43nW0L|0|Ci4L+N0k(3DQds)9nnnL%{w%M%eGjE2?TRuU<1F@2D`;23*sA25%()=Z8ALEN!V1ltp1tku$QVdrFKz;<V^J|VRlK5_!V*gP9Xq4l835eXQIG*n0Y0kb;y5v-<AEY2hDA5?)lfc$$d7Exu%xuecRD5k`pd}EpPrLGxGy}(4sWKYY?fEKHBD~@A7@!d!l$O=6X@MIFJmxAi?Q&h~ixCcoNwYNoT8#PHlcnI@ISuOhc_S=p?N@)w$n9A?-BI~#awGqh#~D1}8I{9~*f?V}tvLFbxM6-lO5*D3B7Y%WeIgvKRH`NAGzGU_I3C~;9d_c)qCCeQ{dF(N=OlS8t3vBuNr`Q9$x2n0QGxAl{S@9S_jTIT7~Y5o?#q_t0uQ;#)7pDP)Q+HA<1bM*;KZJP4xMo=tNdvmv5Hz~iB@9(tj-Q>dHTh_hrH^G&d9Jn=!D+k4^%`F!BXQ>-El66aoP<zJmSl%FtV=Iw5KN-
Y;eRn25Vy`^H9PwRlf%7zw8%2k!(<h-*DrgBEQT=U%sT9cBKc!9(59<ZZVR_8YZuH&qz?14xvcWvwmpKuVM9wVBoQbT39s)VOu88)5PKa|5eqXKY9OiVSdUPv$e()2%0@Qq0Du`$a|WN+&U5NmP_AXOncen6_*i|x&VuCZ^ac}_^Y-J(C4}$S=-=lzR$O%ltJ;SU;1`Sj$rP6HW{=j2vPv8c9^b%GFglCA@f=T#*7fknz*BPkmuBRZN{JmNhHx2V$E0+)<hb%m-4rLFDCWvo?|SLZc~cE$Qd-px=h~xiznZjVAFI$l$qv0iwHLRi-Psy`D0&vcqkl8Me^UBW$haVc{IL{Y_>ZZ?5%E-Te1owi?DW<GpBhz5~6@@J)K?Uw_uZMteqXx#Z%8HV!Yra%3C`;%q;NYk&XY5kI>jhOez+^*9=ZE7))J5{S*g`mZV5_W<_wm(&aUSvMZd|K}NHzT}+3#f09ycqQ?Y-UT_<sKh6IYt;A=z7D1W`PQqfKP72(s3a7f)vO$ZeZbFw>|F#gmA<r$qV7hM{dt3@L3^x;(qfGL4BsoJt|5|b(iZ~Yw5B+9YtYiDVu6_d%ob&92E0e!uy@>g-BR|3f2aqM++a?o}4myxtZJ*Rt7%PR8$KT-?cAfUf6N6csUaWwiq6!9AgLygjwDS2LgbV&=v7bEe->T@ApW_HWd}zuZOA(Ce?fB5`BA-SliP1qesHJ{CH+ja^c8$!XsmG<0&<PszWdqI%x4V|bU;lnH6sp2VCr|cdF(;l&Z-OEuNbvvJDfKs8f0D+Y(U6AHP*#@!Vr+Zl)5Q}waaLEWYaBV6WnG>3t$`3Bg(a=fiPKI`hkOog4uL|cAsm;?s6sN-PIdgKOAn<^O(+_)X0ETZqGP*Z(|A7>Wz7$sGh7a8YrOc~{bfoY#`D<;9(@!nu(eW(;{hjo_hGz44%?sWu3%9aVvB`wY~ZkFC=p8y?jiB+tj4;E@@sYp1|;_TN#$CM#6;}RU%v4-csALc0Dx{W
NEuRFB^%~`E$r-Os=|tnq-!Ew6y=m4jIxP7>c)hJk!<LZe_$C~#f$MiMa|t4F*pkG7_H06+)2H8;CZvEy4VzJ=>pL{rSRZ<-`u95Qod9@{;41q0`BRS#4>%Vb_7Q_zMR!FpQ)v24(dj}2#9y%4>7oWRuuK=qS}MnRb|nJKeo-Q=<TmTUz-P!bs50_Qz*6YrY^t_oM5bweTzNmbqy+=33hMPrF%BXVkR4+E=O+@zL{N7z<W|G719tgacGswdm*muyz0vqlo+<i<trnsii8$0CQr)mHX;%y8q4jCayR{;7LA|#8Bb%G8CCs6Fx!PMK7O<0q;S(m#W25|!a4-*z$3$C_AJt8<7_%@wv78$fmAkOsZbiJZX-SHXTI$zj4g6~DETa5(A+WlE>Si^Lylj{7=&{>rnfVTPd$K4epE%l=G+_)4SIdnse7H3sx5XFfv4(7w_{n|tI`Y5bnFW2x{81=FIq#oN0YS(n=``M?l}(w0bO40%@InJ7rt2X$n-XVZEe!aQ!ZnlD_k9k3pZ~lx)7mNQW}s5Fx_BWA5iQiK?u*!RmJb!_(oL_3-}YqCJMaL3o-<Z5YHg|<cxRTOKx7vM@1iU&NQTJ%I4qG{rumB(xl1K^@~N?L5yj7xG92D0LlABRK5dr8*k@r5D2QohR$3eek?|}3;uLk{R`2-VJct^u@7mok52i$Pq`sfY@ja?EVJgFoAYbjT7eN3Y^v<cqVJMZpO``4M8^gZpepQ8@kJ{{Z~4;J*}o;U0l1Q}&H6~Kw|MxCYVmG2<GjJn+T?pHw`Q26{(shP&1+CWB6uFFGp~==>xdKrq}p##3D(~NLHkQQt-GlomLVJizu?OVo>Yfr<f6=ndl&^zmNt;16crQJkafMDosj-g!IZBM)6u~a&Vz5z9ZYS~3A$eP#azX-$T2K#gV14gy3M?wO6B_#pJT%_#AR^+F<D&oLGSXv0=E(a?PQ_u&V!YJd#Z*DY6PsbL_3_Q7#}`*<js3M=(iTH*z;g!c0x_b
koAIKEX&^CRs7=d0$zZ9!d9*L6iOL@{IvX$^JWFc1R^ckNrPb!$&!=cbvQhgJNVIt3=w8M_o4Tu!*t2Ty*H~4HVSqG?ULI~544G9WoL%D?E><^IkO@8PhePH-Fm-p3z*~br}`Q`ov`uN0%~nc@7Rg@>lIMEiV>ga1c}tIg`0Q8RMs&Oy7klXE58yxKx?J{UCY+kvA+N;=2s`knW83x7=6J^w#ss7UTQyABu%L^&N++QaoAn!I(~av!;F<^8Mf|74?_Hr2M9*8utMJ9Nb)s#VL%5yepZC;L4-1pu2L8p8JAZ7k1pYO?NNHppzFKWn>O0uSO6-Gr&O=zJa23b%{E_4KNz)k=I>N9?dGNz`XPoMngO(wP9Sw{@&NuwO1kbn2$93<St^}hgD$;s*eklof{4uyYJ8DmQTBm(aC0ddtvtL?o9h;PIZCPQqHh(CM%cJQhuO_!6OwiIlu=ZWZ>O9b>_VD5y_$$C0YBY|<XneeG<qLm5`j!ZL%w;7BkZ{7s(jLbvr)`qahP7YeidFUSU@c!hfUY>@6$1SbPJTQ4$)VMAcNUI0U;FLAlerIP(OyE<&#ra4Hx_XeQIv?vF)>!HotJ;R}M#Id@Om^%3C%81LE;=(H;_kde`w=2r%Wm$NYh5VO>?xq^ys_L(wOE;;AKK#G<&+=(uERK3-7ZG9j{8B7FX4Mxj)1NSTd&Ah`U$Iz=(r3sudjF>A?#7?oKri^WgN=gnM3oF?&Y>P>h+UQ-V>xi#H+w}0K<`*OFKg(lT<uZ~^yronY}W5dot(~^B@R|YtdW`9l*AOT?$<NmvM$M61pDDaV4Is$9?4@3aVAblAL9GI%c>&~KB@k7iUwyW_-&NdeY0Awarj_BUn4%;rU%Yrm*Ww4Zrg!X44^?J&5&EnRqIHBi-TOP}88W?6Czz%>t%MP5ALL|TT4%s*e<Rf%-@VskS&IlT)$LCd#hH0@>{LKOBYF^pGWdLLJTH8^<W4->d^(jJIBH5&H6R-rQ-A$ga;QWSy
!h2W`&htO7c9r1tmJz~D54CuG`pJMnfV4c@dUr02Q6_U1mq}Eqz5U9NDSun)ES|7qo$TytrG9lTToq<`?jK}ShkRxeAxwJ})bWF6H$4ffd96HfJy%3X_I-dQ?dGOCz9Ntdv_D-{Y2el!LaqrS5PnEf+%h0*>d)ES56>%zzqm6MTJNdfRAncy8B_CO3uI1il1uCb)jT2~fe-L$F^jgs>BHQSICbRFD<B!9#U#x8F&&G_FmHen&-bhi!q~t@FRVt+X7T46i95}V8uadlQ)9CHukraYq|Bbm=f}EQIYzUbtv1Y>xmO~izQ@NVkJr<PIuk)(YMrar>o0l7cpHcv>qkePM124yc)qgZ>u$hvgTyy*VmPvPU~uAHyBd^O!xj2a`yCq$_p9<hBpsbsNJ^if!qX&57dA#!GMyLzpw#H4zit3_)H`iL?AQ46xdbM2QkGF-{T+yb-3f}$exQW)u{k#rM?EU1W4m1%_q7DPtn8w)`nxd_@V~=c>hfT0PJ}#KJOd7&^X@fDD;dEnTp5Le&!_B2D&*j>b38amUm1`z0|IQY)J4<s<-1RO>21h*ei}AVh}mXLF3>jgWrEGT1GNR@MEM;LOq%#kUeB)_W&PPGhEZrgYIU;Bjq40F;rL6RZXh*DSviiVl?Z_}mr1=Usy2c24%wPu+ZRhZL-QI$7yYpA+y{l3u@ST53t%U&1!N6deZ1|4o;>n*kE}E&=})@#8qMteKD?NFdxxJER$2GyjHjBb%Vk1A*QOO`5x7Tg4s;r-DNs;N4Xk`4;*S#-_$5Y6Te3mVLy-om!149;=34V?h?G&^J`#v0S2QYc`nz*IE^E%-cM-{{EZ(e2;*3VvRwkx4r`V^|Q2l6V3d5u4Z|zk;9|a3Q53m2Ys187%*itOFHEZ2&Qq2u;s^IE<x~3vrX>ibRWRf_rcOU1*O<>S;Re|Ds=M%126SJ^I<D?j1<)zV|1QF$5&~(hFn&ev7E3ZeQ?xF^Mf?jy^Vd|Ua?!BVk`?t#Nm2j_Q
{%_=jxL(xNU8uo0z4yD-YlO`?S|QtCJ6HdA43FSWwD_s@2%R59%Fm<{rk%%7zbPjfrVbT6k@2*S7%V~c@0$;2Nobj7##19(M33-O&t=;qe8(e3eM=qb#AU`=?|pGp%qmH0%~HojC$&m7Y1%XJ&PfJ;@fh=I2mSKzyrw>uyvrjB$-qF4%nfvwJ3#bz41V{i5ewX<zgAKC47+)Q{++1R<Yc1L!$3F^3Op{{6D)8o1c*ub{ZLH@1Q*jM(e}*nkcEjO>5`@A+r!10Qq-UYjdCi?F?=!&1-K`2vN0lF%4cbSmz{x9*R&Tp<)Q5x8C_eCFI>@TOh>EEPmkSIheDoGSdRqjm5TUH3J-~8pV{iE-43`h5*x~~57O>fhMg@PHf`0mIS1wF_QoTkGrD8ta%kPxO$GtD=wv3ptFkMsEA=^k<BD5qCDmar%JThV{0F4c$NgS;?%S21$aniC`FX%#uj-2M5`;z!T&gWX-*VxDK@#xQ8Ac8d9{J^GUd2M5AKx`TkL2>&L?S}+EfO0nzZF%Sll~l(0MZ!J_nWbhI2FTh^)a`T$%G-kS#k7gC>y0T9vwA|qZ=AY)4~l8lhnEc`yuLMfK9c1GY2d;0v5%hj?dv?=F4>PUQ}lSu1XY5n7nL9Ttb0v#?B8a`LKq;aZdNawRq5^yel#r5X<{{v#=Q!!-~JH&MVMs8LIeK!Z;NW<H61roTiL>l2{o1fnP8|FAC@PQH2!9>RXEmE8M!oA(6+k++MT8WsE_I&{(#rPrU2k0za8NnE=}*lo9_F8XhYlLxXH4Jt9C{xRAr{u;Pr1lG2YNE_uV{i<3I2rpY>O%;6+IyUB%8)otn*$8kEMV9G)nmVTiTmCD-ZJZs1IYCrsr_IgH)|NM!*jzqHGr86NVsB7$c^3IxMXNXW71Q`opYGRDX6PZeP?q^GRGJe42M8Tegs;dp{ef$@0KgPqK=#TEAc~P~Q0Ib4CJPHX+8YqO7Gfjc_s=`f>^I;o1mf}eIQWQ_rN<JI#f5zcW
{SsUoNAoKI-(OFX^yOX07z5D$9lCY+jTkt?VK?ar!>8VHF7Vd%%_mV!XGsn>)x5yh4H=gXmLf9{9&h5>N!O&ykCVi=%hZ#IVvaXZY7HAb7e4?~wd)sSR#S@=Q>^u@low+H1x@<P-B3FpGYx*?*O}|~wMN)>)>mE$TSyfyu&jvss4!E`2$pq=Q*S%cHBt!2#=jW6n3j*HuY_~uz4;bT+ml!Ku4f8?o6-_V^sh4QM0XK2nkLBjpPhZ86ECZ;tKQ3CspP|ZG31MYQL#HiE^SCe3}?y79;?b}%B9XA;O%or4xy@B6%nH<$AWJme|4)qvS%*wRx|wd0;9{dSS%4(y*04@o&E(ar7+}Lmtn<WPNQ6GiOx-#O9DO;ypd+=vQ091qp0JqtniC!PKQ2Fw??CleU9<4%05yVGSd;_GV+@|Z|zwjr{=>|ec-5&f#6Vy77{89cdV$_4*{b%FFzZ8Tgmkdh=e_?YsswqB~-GtO^rYxAes^GuuOQ~+{3@Z3d2hcPibNlx=L&2nAt{FC4-VtjuM-j^Eh9R)-gmV@=DZJv$C&*4#bbGt|o1moDOwe5c5dtieCtBfGs_dbX-rp&=xoa{!OA-b-wRbuep8<V0JDqab<Utr=VO&CJS5A`J%*RL6OlRcsdaij%~a)R7TaBLw*4G-e&>M!>Me~?M?I$P6Or%4Z4_vLW(<j@l`9C@CeP6u|9~8--A~r6w`eaQeDLRF~i;;e~o(g%YN<KKiJ%c0x%OLr*)9})C7{V7kD+W!bH;ZT#Ffx?YJ4Evk{)4lh|7Gu&<bHzdEITt1;f!1~Y^yb17o_C{oI~EhZ8m!L=NSK>;w{hbz@Klfl6?pvYg<Q8Mz1rh4>dIXqm|^5lA`53L}4tz?wwBWYqr#d{J+LaG}oVQ=+DP61S8iIO25h9iA5<~>6wPhOHSJ-mumIR3<cpnpC_1*d1*cd<PbG_jAj&;HK_PI4i9lZ+VM*1AL7{L@9eoLzkkU~gExU1;&Fpb=2UBup1_f8!<^
YsrPxs|E0ao!zqBbaV%DwKSG4Gw9bH1idfDqcN4>`Y&La0?oTnK+f8JnJDI@|7zXFiGAf?g_yEgE`VGI>4h{p;jKe2RIRKgn7*?vlUleNiGs}7WDRzX(3LiF+2yUm_^Zk~Hj5qbquIBL6|Hjzsh9GzSubemZgqvE<SRhS+Rz@34ZH~(LGARI|2JhNH<_LHmRAp^w=)E@&^MW&yi^V@=j+^J<7S@pJuxp!pJ>{fME9`!CCfGRF&Kh&F(|ypn6iErb4zB6c6}5CNoKpDI0Q*JtN2gOR`zNHhR4_KOzqkdegLb!`eX>{MB+z0`e|SM|LNDfd8oK650*`KzdnVv(O5A}U0_7j!*Sb)8hi;mUPv6+z=zC&@JUiE{W$AIkF5b;xa7U7G0%Q7Fe!|KS~iL$AwUWl_m;w&m%CXl#rt~2?AX><FGzgpKm!;N^l7i@W=nwH=Hzx`$8OTtN#UQ<oAbAv7e4F*>dqIr3VoBMBYW36+=Z-8r|uB7jFDdy+Sl(;vBC&tXxCD84~3$^|J*?4K#OE$N7|2>g_f22#5-F^7>jMjRzv8s6Y?9=aDm>hdbZWg&mp$~hU1bmu-jyfgRLfpxKr@825}X++<rSs<tN=koyH^w(~Hl2xY5dyc^Q#!qG16b?eUX($?gI~Va+OD!ZMASa=?0quJW^N((AUF$Ly^TDZp}7YuHYNbVK9wd-sPWpd4bDxN_unItIi^!~Wgs^7f58>lIBTWnEeqM7E;oiQF|o;gg<j-uYTcc|$X@OUD%I1JGz)qZnfwW{R_;$NwD2rdW#hl64^=hW%L$aM?rn4Q3Aqr<gZC<qL%9m!dLPAAn`Y6@=`SLd#*;)VSmc<S;FTJZgOs+s}h%pD6tzSHdb?Q3G{MB!7$aXg#^eOF-PMHz#0VcsC|+$1UsHx1on@cRgB)76@lYG``ti&t8K7yHRe<`g8YV<-WgA$%QQ`ev4f%<nc7p3S&;ilCV+Y7UM~~R~*KEDI_LoO}FVoTq@nO6DEle=)PkB
x3O)K&cme?dG-1cYd`rQaoVHeqE!bu`t4(%{BqQs_>V()V=x&WF9hY3mArMy*VOPvV7#n7U=-!o?HTWA!$`{E3lyM?R<BQGr`iK~+q0L>+^=B!E(1-%nmW`|l~9&S%n*heNt2Nl%{591k$twRADLRvfbfVcCVs)LJ_khhQmYm3CNBazsZxr+3eL{3D~1rEqALMMI`5qjsMCH#(m+cX<Gm$5&-==I7BwJ{>wJoJa3pqKyj#xA90Fts)0#*0xXlH6$-0H=G?euj`hwzNjXE^ah9Db??7$QK9f~nVwkM>SifTzuFfn_qiz;QyMW?{lvVp^*L4+uFAkI%o(0H*YxOY&%v&u#>Kc6b0b3=YMmtKd`8I*AZW)`;b8j^)O#;B9{7jtd}(B-i!^a;E!(;uaWg-XK_7qG~L$KTeS?HWB-KUjBl0b>In(^D3}0R)mpS`f|TeB3y*;)(sX;BqZ%N1PRzY=l-*jR>X2C<>h1fhp9eSyPs9*flHoh+&W3Wr33WGM4&1Ox(qPc5W1Fp6*f^h<^6(|E?v&Ae#h?P?$KdLl2wh0*AKqhue?M-HcqDpkwQyA{)&i9!i$unmhHZu;geU#PKqRkFpG^n?<lNne}Wb`y@W+zWVO*0WD#ydhr(zuEnqQfqi9JrfW~nsQMQR?m7~0){E@neJeRBvN2epk8>3LEs(8Wfnau_==Y-kg}r7JnYk>tp^J$>1Y;aIG6HVG2J<|;Qwx(CT<;$wFckNiTXdG!)LUK=59evE6UjQl@Qn@$R|_r~pZnU>?xF7_7aQ&WbF^}QW)9qW(B-S_p9!T5zcQKg7znZg(Go{DWp@(`R?vmi9HR-K-pbPK(k{pHEwz#R@dq+GRA?RGHLdPdsh&?IxSbm?5gvadFk3$sEjf*h5gV<LY{9VFE~Dd9KVJIWo7v=Wws>5_#8~#Z!op1V1Pw8(3()B<v*PsFl)zNJf-PLbQ-0zs^U*9(!JLK=y#Z8~-6Y#qG|>yD1UgUcr~lyaG+YVR4pQy$
)q2c(ERJ~`1H@X^KAyb7zM*_42Qbn%K0h!XoQvqFS8-CnZosqEPBy3UGmEmX2J2<v>tw09LYx}ja`MG52+%B3+Vm-(Jj>NTNY(=ft(A2|SVUVm9w3~iJ9MJhI54svp`1#<;=mi%?e<Q6=T5+#de6?CuasgHv8#VER??vU#UkeEr4PUa6NzJZ3u|Gj@!#Z$ytbKSH`Sd|)QDvHd7YaMZx*dasoTQ^rg*|?ep)i-z6ExN<Hzm@-6~s&_^r2uT>Fu28R-U`-POJtU?Hi96e!lX=-tipVnwF*Ocv#u=L{-KE}oQI%o&rU4HS}{GDC@wb74z#q;?)?iZXq+vI5{)gKv<wV1;tw|Hr~2tc492Nuba%tVfkxFN8kn4s(cKdd{)O4JP%{97OA}HD=GVwZZ)J@I-zGN3I-dwd#*Nxc5Xx+ERpJC9uR>9x6Wz@cIEu7?7yy0B;AH84tl46W|{b{UMe09+X**7oWFpJ4F_822tv27gi@heJ26m59uvv$C!oS`%v9;eueJOCIN#HRB&kUH}EI4m^ypgA`!&TH|d<o0!Q6HORzjcWZGuF&MZH<)%U}BKsB6{iHn>ic<vO~hL)#%x!*#oQFSdN+Qg_Zf$RJWK!<?##DtYFN`VmHL4v4V*pq>!p<={T>_qcwMM5;)X?cx&fd}p>IcQ8$Qaj@8K})MDHTc2jrRG^Y--XJg4PVtJ7T;<t>KL?(rk2_d1(zs$A8l^Z8I#A%a!GQ4BCF*ZolM*JE5XD&TYXVXXVQzB8eY!jwzqvN;~vr5tv?Ljp;6du(S6uF+Tya(Ww0O4PIOEffFNS0?|Wy=*&YEwN_`L1cJBA!_FG^saDbI$>HW(4R+-GAE&I;gtLSHe5OvK%-nPTibM*Vqs?M)sgTWc`b~3@)-&J07p`hYhlU?RtXuCXL0ZAL1aY4OrouQXC{PS&HG$`KoIcn)pPK*xIh1=Mu&qbJh8U-GaA7V$8vv}IXGGt{sbN3l=1m6~EN&YWK`{(F3=;cQ=Bu%l6
G;T3CSHMBnXX}g@G<4kQssu+3EBo*L+1&=Hc+|XwL*gO7kp;(V=KHWBk!QufeNcmJfMT<fMW5%pO)`s*GM$*k4k=No;5L)Gsq2ztLe}x2`ybavEJb2&v>&Aa*Q#FOUynm*aY0)*?%+GtvGnkoL>|s*nC0*tIKc8eV5}&zjzF7Wgb*BakZaJ(GNX|I9Iykm0^1&7ZYm9ksct`wX<2aP?_f{JV`g%TUFLMRWw1HLILj2YCOaiqT6!@ixr?E95UW383_ZYE&)a!RjW<nAVZ`c!+JGK3o3jjj{gOej{kbG(y20ue(;>5>;)Iie4mp8<B`I&~(U#I03l>n3@uMSjCtPOYT*$;@rYQmM`Q*5J*;xINmeumOSe8a^=+__^VlqS|h}9mYiR(D`HxZqTVE^}|{OcMAD>P1k+>DJAXB3&E^}3K=K$zc+(jXt`ow&MrhO`Hg7Ezh%H>3k0NF|=s20#ttkz;+2g^H|#bDn1RJsG_ai4lUXdlE_Ltd(0&0c&JE{bQ?Y<yD0s9q?$jn>-W^GiWYIj<&KF3oq%7>kz|k?{nFYDGXGzb=fBN5$BER05fL>?>VQnnt~k}p@;Ue{oov~Sb4#XrgfTYZ=LkC*@Ta-GRmQ<?_@L<bKz0oKQ1_Dl(n{)tFaPLI;`rz0ZaAr_db<$i!=W1p}%cRKt{Yg*31k!D0;`Y6ah~+T2~WRr?$%{%4>_$<@f0fbfmr*4%(7f%K6*<Es)F<I#IQ-=Y1GaV|Xzrg6^Bn_0bmh9}?Mbo68-F4=ryUCR%{Jf0qwCC#b>yLD6sHe1>4otw(=B(xb?bGLL3A;CQowBH=n@h~JJI_M;pXEtip=&fDh3TIO#;dkSx#TnaM-3AxC}@egbmB&i>n?1$)HQ^)ja9R(#0Ca<Iik`(8bNHYLnsO}*u205Rz*C3>p>jq95;4P*6De&5seMeOYqeyJnE(PN6%rv}8V*KeKfqwgB1Lj6%O-kV#4pf)MrE#VFL^WaI9{WFR$b9%Y)_vKrHd*pJ
`l}X4J*mk<KQmP_A+^EB9dg?md`?{YYS(STr8Q-b2L<D)eV(0(s%RROrb`8xyNJ_+R#q}gG+}Ric@=e#<3BNl{qSR;d9Ux{tC2ySSZ(X8Vu-cYkwOzJ$Fc7T=WKqPQ1e7Wih6InD*?jK$0O!)U=P$>(WmSeFNB{egHfn~4=P}&W~Cu)aobr4gRUtnIIxtfB}yu)&=%x;@afpF*?VlNtmtIvbeiknl=>0@Th6O)cOW~UcarX0jmefezLGH`N@;tR2?C`=V2zcq?&z(BaWsj~;yA*&e()Q(Bq1VJ+;xfWh_)l*CE#z~Gt_vXz^NB$L31;4(RYZy5@ebHhNEld%?p!ci7VsGD%$cwfOtp=e7JxOG)}aq6aa0_@-nhXB6R<=yWi%EK_+OST@o5!Ovemv8S3U)js;zK+MC*`$C*956?J4J$E_(xEfqn)>z%lAsJ|^hmLJ<o+;-%^zYm&G;DkDo6^onJlfdq&5D*-L(07vt!xILizm#wZPbe9cgl5yk*uiaYwGXkJ&kS7(L9XG#t!w}0iUKwkLA!*~=&QSa13oB}PG2L)4oMQA8N3?jmNc$_;-7n4z+x3Ypl{JLy$FKnO%*<JMIkt&MQxjn-Ph7eKveRpiMGh-l=p!5mhk^h@S+WnzTlqv4>7u@PqpMdvIKyK5qqZtV4sNNoz%a6VT5beu=PJp=W)#z+IhK{xYsMeO4Dew(@_k^9I8g=$}-ud387nKcUQNeTUci+3Sw!QxEd>lg@9Px<a!p6CYJ@_#9dvcUiM4>9j1%w-h)m(GR;Z_!YZkpL!z6fq^1GWv%;6GBnpjgm>xdE+zfJ*>sbu<RHP6b+KXX*I_sLq+RVF_eg&Kq-{v=o9fsSBmN5~XJPo?kay(J$ZN<hmj3H||AsW`1_77y!5dXmR%ce;*Ko~MAz}f{T6Sfei8ujf=sAvdO_l~-_Y9NrOBfe7|@RN;8WWELeB*$AJK0qwpsdhWyQtDSSdH?WW(1r
"""
N8_WARM_B85 = """
{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;3(rD=Uo5;s84K!>fh?-x?!wwO(aZvJM|*oGD@q9m{~+_Xj4zR78!7){#668Z48;(i<talH-D#Pl$UFYFI50E??rH-53q{J#8=4d=4=<w&X#<>V*YeC1oKlo_ywAn`G7r%#PWs*@q}sFgK5p8?PCDrZ}M(OVioRCoz2q<g4r7PF<2c2R|oOsC68)5G2Qe=H6joMv8`^MD?EJA)+5VEc~sMPMPG{c6`?<dQ&H>+OuvKqK=FH)zV(I(^jW<}%-sSXZj{Q+{Y2Po^dtkl`9TWQ7;{34UB?K;4nX2VAc+15st?^DdV2v>;8%?JkDy!5TepipxyjLe#Lp&PM{Bm~#L|*XY|3*eVP1|`g}ual4`Kq@9Kl7u^FIwIhtETFGo(Rr0}_>{2;RzaU(ViqlkFg{CT*=gOxNV%A_h=5&BQ20?}8RE9rQO-W0|O%LEaX%TgtZtq}q(kEq!=NGpXN|{6McPQ2P9ch0tx-u%W{Ogs`}@j$>0C{1G*Bk!w~HtrLYRC)tZR2h@>wYiCrKVw$hV7;r8ke;_QRCKOOs=5S8z^UKt_@z9@<M@L4H&`0&M-G0A(P=MBG|LCIj<)S`MtV$NqSx28oDiIn6oXi`rxq4f_EXNeSg&{Bdn!8i~b7T3ij)|xK=4)hp?uFsaHvDw9(lF#;AkXM-g^jCs^&eY1g5E4;Ro*FQIyW8JINGEeUX|8s^LrIrY3lXpkiSjBwg|G!kZpGI@VjpDKQ^y5xoE_<*WIF-z0tiXYiv=FDuBJd$~Zl4zOniuR^8F*-m9O*d{pgtX1E)5y#nf-dy1yXC_11XiOj4c#ME@23U_X*m9}>9mF4Tl>~xtThd67HF)}-|G;VGjXy)pOV;Q*9TNyN<MrkdSW7A8d-%m_I(nL*C?;P8M2nU(38(A5VQGaRY9+j=BXnZ8@XLfwp%xBF5J;+pi-7mXMwtF)^rC%gqv3Qm`!ga&9`)AwkDX)*BOBykR8BUxz
12w3$H(j-=M4i7<^j$Hx!p?jpRH3*2u1^}otdrSzzUf`rekmG&!14V0!5J6`=E9y1RAdRLl-aftE<MWtw^olB8_YR*ADbDt^Z)dH!mqGJTSlRq;H!_kjAQ=O1T>I~+F=Rj*V<2nj21&duG+T-eLFH416k*8T>Vv)k^rO#ra+-+E!|6;cb5S0dQOn5`8XdNm_k9~_6{jq;3&oO-BAhv+nNt|n;V`EV^InGT@HP(0&Zc0Dw|wgVyl2XdR0reUWNhli4e-JCMmWI>LOJ}2GPVay65eud-qT4l3IGaWYgr`>(GqWaI*;ZAd9Kf+EkDZN3VB>v{x;b(2{D#3UrKq{mYCJ=gm{@<6ApbzIbpx2$%=NnZuzT9JYN33t_vD6i99`2gH>ait!Q!aStX;GrRoW)~f$B554Uc8Z+ADQ))~O=>LPTKvNlWHFL{lw=<6WZ4EE+`KuR(KJ%ml;%Socs<8hrVwz_M7^6^%1@Laze<Kf2#7UlFkg1~D3GA=z#CPu9pn#46XfO@p{{7vNB=pHugg-ePwPtI5d`<HWq`4SFh-Ju^Te3o1!x2feZZNGW$`lc3-Yuiu>B1o-GT`@iCg{oHiOEDG0o%KQUb71fs%q*2(}D^SsO%YS8s~c<fF%s?YD!2fw99C!d|_Z>QNZc5I-I@u%p{=6J3Hq~IW$9!p!h{ac$)NL5pPXYNZk`n(EiGG*><}l>1Q>EI1Lqr2<XYq;^r1<#Iog}uJjSK+)7hYvmBjn9bTHj@9YKn7<)M(T3LP@ACTXX(%*p-$=FrOD8v<oQ~qT&^Tdg2*e&Q2BpwF23Dhdrv6VKupPBhMq4@n+D{Y;0?2=%qajY)fRThqa_jAvNxqRQI*xnX=>-K|s9H^8ylEp&|gk=zoBlDKJKlXV#m4vn|h%k428sd2hC1-H_P`q=|N6{wBv=Aag3ouD+qC)duIG!nu8xdtV?2-}<p}P5bpUwOK^?=Krin#m<)35X+D|g0mf_1Q{XKY#(7iU_)TkAjM<+Ub8
X}-$?2fGkl&#~)#1`nfIy6KJfAVOWblW$y7*zTpwa%}D4Ad>IMRX*x<$UDPCtWv;Kmw9Yc@Uu1Uw9eHae}I9tLeE+Kq$!%tL%Ga#>DSc$q<1DQ#SkhdS<19ouofQJ-}C59SgiO6?05y&BZFff++a)r`p;fl#pN><jcqDQDXmOn3FCUB;iwZ7zA&gQdJMe%TDN!*!p)L+njndjD;+(b^%*jbE$>QxS|2+K7Z4#*iZm#NKl9e%YgsvmG9eveWrNNo34c$}kTlLqHiFqq#dZC3ixchyjHN8*-T?JSwbE2{MV~_O{%36nDnWK8zx?*y4zlQu3E@lYJ>k$M2{9)<bBOaA;m>uU97UkUyAr^G4Pjek#po$Yoysm!xLo4K=ZiXA_O$ww+MY_3Yy}zdFW-R5B2X5rMPJO~0E;Uf3NGCS#M|wMZz53cvv^zhdDN5GU{d|ask@;Iik=MJVgMDZ+V=i{0?xJj8hc7kh3y%%5;$Y$mlz}Ln5lU*fVrk46(gG6CU-rdxnEET{h}wR<Rk#5p$a#&=yCRRLo2KNmEz|JdPdD@zpMblkYfBu&d*Za(-*v{z`<thXYYxHj5~1;IP(5xf)P@II-nvz>o~rD?yIcT{aHJP^Dd|1GpVEW0RaU6VC_%K{9;|upNg70QVl=xExDUTKv6(hsg!if>kHL<b!cqctF^%M4%X$Sp(HVDt{dT3lkZo-X(bA}H2R$fXXi$36asTrBSH{^j_cx+a?U{!(&^TDGiZE;Z||N3GTBw@DQS4E0g}+8Ws9ZH1X?HE=Zzh}<|N=veNLS(Y3pnyoC?xcM|GqrQYf!d6X*aq1{_1^C}Z;n!R+aOu&nK&7_ol;GnYE7=T#Sz+e?#LmJg?r(O?3xmn-)3aM;8eDNP$#6k-WjxeehZbFr?!GyA^*qG~W}=q+D2Tbjm^oXuCLiyRvQV1q=35ZHR};aiNs4<>5BUa*h&DqRnamx|2?`rJZ~Wr)4GZMeH=ll}D}`~v=}*S%>i4@8rLvi!G!
88oF@&m!$~9DQ~P1qx3BSo3r+0%s&((y-)Q8$`(LaRVFURLXESoy)VT5LV%br21}-5blI}E{|NUI@wiL9vb}gGfkU$i_OZ^(@K;;r#3BKALyY)bCq!J70Ri=1UThQ{Iw*<kP`955#Sb6Ee0yUgJdvK3AwZW1g3T=E%u4ya}fhQn?kaN7~)6`Sqk^o6lhIVnK9Fo-z{j=ieA2ZR~ZisD1`HGYO_mMW*&ruFhP{~%NaOZn%g}L7?GYBbIOw)W5?UVC6AR&L5~!-PNs`NWj#^Lb^dWP-Z|)C58bb89^?{&7J@DbQ^W^nUY%s6z)&e2B>VCJ3wE*<XF4mKoP+%{ir3bdQY|uOwPL=u>Es8jhgkyfu_AD?NlU(5W&nvL!bt%BAJ8Wgh5bu3$6$jaE1~;%0iOQ~<vyoJ8fP<%15QsdXYlBtt??sih4ee+d3`Q!M{LC(iYz^~?yy_gHC6@KbC<vTdkO9JmMCn#X^eDw1d9IJn7rX22~e#_w`sGwIruWVPv6(bWy;Y-#KQHr31g?MCC1J`<0W@=OHSKRN<49>5;=Wcy6qy0#L)4Bs6#{08x_wxCg&cZ$EJR676t>X@TutgbyOGdd$p^df3xn4wBckOgt~`t3z|3lk9Bq^Ex1ocs7GoN8N5Y<H>5*Y1{luk*HcKIGpFlRY9($+v&Q9WUvMxNOvd;rAGJkO93<guV0!tx7!FN8WxfukNYRdqSdLTkRJnU~Fo2_2|6Zr!4k!a;e(2tl^-+eHL2J0VBf*olDFL_4e9gb(Hs9f_rJK)!GESZ!bS?Vwjgb$sHh0wdp^!%RRko%@2#a91g@IxW7hy!S-L|MZ1(#1NC++Y3pcZY2MkouA$@#^Qmh6S=L(nh;4ppgu$_=D_auTc}|4;<;@I;jJo8@C48z3bNIQ;e9dXxU<9TsbZ8o#Yo0;z3imG&ng?yq}VZhBLOxL|tbt;>56#gUmeO>z~0z#$RbfmGp2p*H`iwwA^RGxQV0Lw3w~k7}U)pB_z_P(KuI
!}TD;7H|Umqw=x)P`)Xmov}z$Xz;zd$GS|BsIV!M07aebzwG*ySg9)d^ziza4ySDa8cLz1=?9liiz_mzq#+RVEkxMDV_2tt<6xz2Q!6C4C`#oThLkgCUDtX5mVFAW3cBgVs4g+mLc!rmuIG9e%$N`*@I0P8q?rc{PaN)xk~9vcB2^8thmyb}MYN@l>#_wR+wsf2(<s?d3EOf!65>1pPRdngKA}v~Up*V<<u*r6Une2Vjr?p5_l+TG*H$J!B^4pw&W4<*oZWm|m!!8j%!!NA+|ep@`aC5Yf}mSvg0Rn}>SX|ofIrZ4=#R(<cgcyms{grs0pxIWYd=F?HL87NB-7^!;`LXzUjDjuqON9<04Rc-m+bti)cq+BE<ik<K5LtfUE`K(>eob(C|TT{gQ|FeyuZtwzIf&Z=9{pNs8ob5rd-tH$E0i%LA;`%R_d{Z5l+}!L9mLThe;GL=C&DuG`bku`IxEckeat-ej+Z~S}Lwj;W}=Kn6OLGDn(5qOiv$&?bIU}L*Sf345T-;){R`GtQ%^Z=?I={KEJ6SPNZpKDdliy{PM#lUAVuW*NaP9{)wVL6mfbUP^@g}Hoom$hsy1bxzV>dOI8S=U8a0)qh{3~TX8K1bM)cTvF1wi4~^03{@?kFXt<hKHUR@YpQ(b>Z+Z!%7w1Zjvx`hpueZ(R33mZ(s-bdNX>&ooqp@=gu3uK!q@!;6^7KRNZ_g~oZ|}=ng#j$|tzHKcF-p?a4_2=6c}_>b#3`$&bY1zim%LeYL;;5)$*pNNCCKV6s+lUov_$51jxrMm6<}y%<$&2lgkBR%{GKYoB{(iSSXEJ+2<4A9sxHTXB#*c=_9BBNtv67FYU$^^u`zKD(fKeaR~DiL@a=)x=T_cf_OZ_+V}{>2FT!HsdZk;C8a-c@jpJP%9OYS8NQQs>ZgF1?BG1@%+e~fY7!fe6lB96cO0su*dd&~^XF*Q;ZdSNNr1NNdqZmxWM=7{(M8Xck+EHVOR~^uwa~;|J8hyCF9ycI9
=0lrbV1T~r6wg*2-7J|KCalPQm;w6oozA?4#eywcit8!N{<oVV7#0YinvH{rdWV)4$1v@zi1b&H>;bd(m8I@U2jzDgO&c3Z0?%NdT&%-u41BDA?uX_nIa#F8_Zzo;yJT;iX?&CYjco_KJkaDbPLodo6Hp0-d9*H%$i9<CdXkgUx6?CMy|vIg6e|`zM!`DZxBC<gdiR+1(Yi^hRTM<45n-Nu6!3BDvyq<6^8Mzy!0CPwqsUrJ0e<3K%U{5%j9KS22sIc8CNVuD`d~jZvo%s4w}I1Ag%s}IAWd0^F9gji<pcR=CK^_w6}>_irNLAFo3#N`!gVuz`Qw{fHc0GU?wELpF>}e3*LaT2uN5fLTy}1eM;RT;VFE^NLwqa^{)y1+Yyz7RChArGSe4`bZKj2W+2L?>RUS22w*v!+bFk8fwK`<v@xe=k1s0U@475q_70R?hXf(Ba`t_6!(!d$g%!7E{Nz%c@sV)Vw^}lX$HY0*HlC(wdvkh>IVE=WLH=m$LR|;|ty9w~NL-K^!@iK{bt~M!-HqBIS8@+`Cp)VH;XCpB3Q3dZkeL~(*p*@uj^2eO(Kl<5~YcZ11{{%@Qyx-(GqEK6W3U0GpvhBxf7_tHcB}Cx?MskIR){Bg3og{9(n>bIFv-f`4AfE4Ma?>9c1H((?1EJL%t3%x+8-HZffq*Q&ejpAVApz796FGsD1d`%{P_{Nvhhe^+2W>=}$%tM4O^HgcF~j;M6mQJ7;nn3d-D1+{B83H`%TS^ZyanlNDNk*%l9cDjLgWV2JdFc-+WlVJ^e!IMxUezyZ%U_GVXi`8+PhF`)pvaBpgOq$T^6*EK!cul@ss^T!c1R?m?#28RJ?25VBSWHm&r54a+Wg=Q;u4vZRJ~rWK~xDH=!BYme{rk6*osC%sQsPd?3R<WYt%nB6x;OMT8VGhnLsx(ixmIvgX>tS8ukTRe;AO_v8+qWsd%z;*h{5D|2c2O$M>m%UjXJCx6FfuM*siN9<z`ykQ{-Rg-(In0sZE
i|$TvmG2VzX_4wTAmZYkI;pMBw;xEa4~TJ-3XKr&UQ9jgmKM7rT9G$r98Q8W)nc%vu8C#TYK*#$!?EdTd~liT_g;<XxWq<5!Y)>&_-6_cR4bdVe88_JjIN}(TP2)^6axm(xe@OY%xh6)k=qmpdqh?*CsI-JwCnMH`_LA4Y7)U$x>Fi5O39+~Yv|}>UTnu-Z9Rhk_vE)j!0)&`@X<z|ydx>6rA3G4Aq=<|_bw{)4FXe8xo$QgYM{P1?c?tu0Up94C2;^c1a#9ir&*C}1dKh+H{}D%h@fbG&0vaB`??DD#!Ef!Gp4*8%BQt+%rL7)$2{yyrSBgE*J(0s(A7hhor<(N;~r4;=NyggB2hTFeeh1f3~D}8Y{@Fr!lqzBa^8WNbd&N6B+Uh0qVS<b@}*+>nMdt;@}iVhQ#pzmpYZPp*A$7Rufd~&+_Nc_Sq`-P8Ux3~gAw|O{4}t_x7fKV<C7FG7;tSZ88PWw@EwMf{9`gMw8s0$u}dlC!(}JUlPkcQ7_F%D?)4V&<+HZDA79Xzm6om(w9<XKc=+RkR#M}5j<YY9FIa_&V)=gf#y+(gsSE~Rb_SOH4ttj!k2vD|PIlAjubt!}^k+pqjSB5Y|JrJa6e-R64u1KT@11+*42!|O5)zUn)~^lT;?~$hdRmT%j=bk>7m1{}TCxLpx&^bf2(-ZUze!MR8G@Nq3hKi*TvxYLu9Pq*V{A?s5`pjr^*3v6WY}Sw<=%YmSPfvie)8_Kt$sLsB$TM#u1g0$6n7gQFf8WjRk>zStvzmwIWTY{3|Nauo-+$}H9>4H>twpZ18Mbx7^<}XB0riPuq?Fc3Jymg1DHac7GmW))Yx@I*>)*@Z-R$b4(tnGtB;@}u5JD4j?x8{dxwhH7=YR7lWWXEs=pVn@{adtXNb6BSOe0^CKc*pFL|dIOC~fI4E^UW{2pF+k|1(-$k!25jG&W0r<D)tIq!+~rnqE6wRt_`??96;#*}oP<&*lq(%zqsiRDX!#l0KlMJYKLvRZif
4?@GMH2R(+uL&#_Qvd0k+xF=|eP(p4g{m?03^X)%!nyK*v(uwL5jqOD9{bE;b!3GQDQ<CwnDSlA!}7fIy&k;|1E~Ms0^L6q8IMOkMTW?y;5^A1QvGA!)B^et12h-bs@Z(o%J;9Nw%yNJ_tp8K)!E!i9Ig=A;!KI68`;DKZ_HSzD{>=96R}|M#&W~dG8tY%R9ZlG_(nI?L!E>axD-a$+FJ34gzlddGp!i@ivum0f*0#Hi=_!`xHjq^y$Ou310YW@*yorv?2^$Pz4Ni(vZ}b6B63>i9}UHO&WGz6#`WN}Tkvio8c|k=2s6JcjXJOaEN(nLKGybjBqacJF0ecCfEh_|oIj9?Xf%%~K%zUK@4ezEP<-0vpZ_<<AR5!>M@HbiI~ISL3J<8FrLPkFY$mFDVS(8K7!H;mmVZax4`Sx~eH*&z|J1veeG5-Jflc~ZtfO!Shoz2H!*}c;#1KL5lC}R7mo4s<7r=>EC4opbif%82wm42l%KG-nKlHOMI)BU(c$8H*kpeSmA>%PEPrh6g^<(pSOfE~=ry5pP79+OaM+kbeY`P*KdA#RX2DLgKkK2Kq=(AO4RT%FM@D?sPEjzgg`%^%~jBkPY+|1!1+h>H-DTk(i#TXo}4DM8fJ1)_|=mTsNL7-9aMyWRF>!M_#W(vDZ3`rFsgC`*5ob7@gst}*LqfuJj1J7uGep3&%PpUAdQSY@!<!c~;BJ*uslM4^tk}eCUcjByIvc+ql79{$&hD^pNXf+WBlAjeC(bCWgZi2x?;$%5u_ALG2APVn+^^D>&lOXsu#`SBX1aP?0@5Su>!~}M%y%>gu>6~ZJkSfv)spnyZ-|hs5x|~9$&>hdWGsOe%%OcU}?w*b}rLitvaN?7ZOmSahmaZixJbVmFs3o^Z7VyZ>6p|Xu%yz9c$JtTdYvKm_436$paB{6~)X8{ivQI1nUtj<ebbBTtDTRUOoCk>jbbH;4h(_L0g-b#tA0#4Gu0!qIe29(;gw@lx@14BHLZ5?pUtJpN
a{PztsnKH_dld{ZnqgSHDsaXzm$!gUUzG#bUHNDa(k7aW-Wa~OMSm1w$-1ylMe{zlGN{kdDN>#qW-3kDPM#Mb+Rl2@*Cmsq$t~V7+I?%`5K<tb2Vpu>_#PHI#C?P_%~sv7tjcS2`G`=xEwZ7}6gmXCk57se(@d|KdKEyHWo0HJL5a%7lLK<FDwaa9TQD3r(wmqLlGGo@n?Nz=GX9D}n91I(7~b9{;&j)&4pu!Yjh)01EFS;V|IsJlCmsLmLL}^idG~WeQV413wligOLEVt8?YtpJ==FpTG7;@LZrxpGg!nAF69*0nW9ryVStzZs80JZ(Km2_=)kqBw+xv+HaK%7cZukWBv>oFZNz8|@FE)7qZi39nR!kqAv~wmvw=}2UUBCgY@lZS8v!9lNCf&}eM$3J{?9q!Jn{<?c(^Xt%W`G=)>|7P?p;LG|-i>7BDESM}YErGBR52(U{hjm1V)XIC+<GuB@pw2%5R(8iN!#{E1Z^CQb{2x%RFf+W6g?Z-i{G^OZ2^Y`GarY3uDadO;uljDWm4M7*UF+pIXmyRgBNKi>vK3qTQS<;d^z}mIo7K=ebva**2Kk^?WGj=WfZ@D<X+^q`A?!ONSTK)35#!Z@Rk>TV#m2Y!zrv;dRkI%^nv4o6+XoV8YE74B1&ftx{Kvo#X1ZQii>O55ys=!TcgvM?$fp-(L`W2q^7<?p7{Xj7hh~c{3hdWNN83<<iT=2MY|UYlo9?aY9lPp+TGYEI1L3&u<{+8oqtKCw&;J(2qx^^44AcQGFaK)q*7Y9+!VP}*|wSTrlmA;R(C<=&~ZSU1_5sPn?UC2Z%WS(zFLE=|B1O==_d5X5rBql>~Vjm>gomJyq=0Fc9ihDHL8$LK8nW8dl4IToBVp?5{&i|mf7To@mzY*D~}HkMEFT>-j(KD>a;-H_m>$`SE)d#fJo?9fb)%Y@QRwjK`(3;<{>g!xTbxOe{ds7(diZF12y<01J1Uq_EI?Vs7Go2R$q+TvQf2>ia}by0F+4x
FbFpjW9F2bhDkgI2Kw^H{QWh4zXg+N7%CpIdrfv0-bW3Ds#1L^iakT2Fk1QM;Urc#uO-o>wc(7l%Ereip32JT4BuO}7;qp`KPTT0<Zv<TUxTQ{<O4QMdzpc-R1HNBl8}``8DpXCYU<z0psX<sGTUJDHA@t&AKsWVEKd)jFHV%$YB{m_QtQ)0Df)o{PmHk~Qadx*Ax`|IEi>)y3Y0!WN2^`?O|Ae?W=s@tRDMlw5z=YtP3y{cXC;FYdJV#7<PGN58ZYrj+<U{dzUNxaHnS^qsXJvkqEpWP*QhD@$j?&cEjd7M@b;}^*9LV`^ZLA*c^U9s06SJS8GZ+v+}qQGBFx!rk%Ao4<xBNn1!8PD4Y$fXRBvvL)unm_!R=SKHPr`-BVV+nXR1@gWv6*}cmA@Lkp@pM`&?wF{62P>GDZ)zD~jl8Fi&k47cDx)^?B<TOOn_w*EWA{4)jT!x}zo{v<P9;GMcb``{CS)Kb9!cff{D{U6RqC*p^GES|?>yR2ZtTb&Hd9e$R0J1VDW#I=YLjwin&azTFh62xt(<sZGxXwbPp0^kZ6u6J<nU@G>og{s?k7oGg!5eVGeDPyzj!!7eZ=#IIoPZ@DAgL2eG%=|s5C<DA_cgV?`8T<a}}gqy43oQUl1f@sG7$5MKO7zIi-$KmUJ%{s)fCU;2^4O-0qM|b5zgOSj{C%XfrRMBp`WA|M-@0%Py`)={Zxdcq|Dt}OfuDv&F(qm`_e9%q6|4MkBo5QA7N-FC+*KiBz@lh>{U^Ke5bgzA0(TF@n?M8^uRyIeLO+Yp?j~=ro9Xi#Wns?fe4v`(~1YnSLb!4!0!Z_IsAo~MNpweOWAU}p88APh1M^55jPraCTjj7h>!#rFVBUZIBlU89C*DyDgDEu3un%%(bj18}{g0InD7PDo0h^M(*4m?Z`T7j9j_v%A-JoqZ_x4Gz@ml$tiZ7PwYcwA)D-AYo)2t5ZKBV#>7ts*ITLx(;`Xu43(it)b5o>d8VPNmvJ&NNj1Ke=v^
$si;US)kQIwPm>t<2Zz}>Xx<0CJp*QWui<)<;6pyms_FUZ(hXmZ$UM5V>mMZxR0X2{<poaOV8nM34CnJQ)MsGFlVu(1`qEC>IWWd%I$^?_o4g@o*Xg&<p*fVcg-KG&vz{Ub|1D#KqByg!>)e;r66BA(dJDaC{}SqXjU5n$OI!O>V3a@Wmo`5L3W0(AQ#P&Ks0`zPOlr-3G2|><ceCVk+c|fs)WGkIe1P`J?%R>@*1~X{q(UQhjAM3F}_C%D4lR@ztXHAh<ea;TG*(_mYfgw8VEIm;`>Z}^Ack1BhIIiQ%37X^)qup6nH!;gUf)|qY@uq1c`V6dY<YhaY=&kcI{Lu%mSx$+|s126y=BD>IeVeZig52>s0{^(~wA9ug4ao*3%T>tc)3puhz=Eu&(_(gZAtdbuB-N^M}X&U)~Cp-L>#i*rWr{pbD4GNda~sx|CKB14ghgid+U)EpmfaLvS{lE%fJ-&;sWm7zYKCelF$nWAzV-aY}(oc?lZ_>i|1HLveHHS=?@~g(ql&4w4E0uf&vv;p4*g9Yx9^I$>C`FZ}<P%-~Fa-t&H-uuF8W00000*f0blBXO5_00DzS<WT?sYAYd4vBYQl0ssI200dcD
"""
N8_HARD_B85 = """
;0vn>$^ZZW8Vk2`noMLEP=UaG@oB^Lbu~_+%SrpwPg%U(rUwIhlP(patu=N}Cd65-Ehh~0x$m<qrZl^2r(Nxl@*8}-ys$lH8$8!azU{ib?z7qH6p#@@dmmP*%AbyTQ!GrG1=GF4tL(n$kM`Sye_f05ZXVs_2)VN-+<ojP+>=X2ruTM!tRl9(WB%-Y1Xf;`w6r8k^K2#J!twG*y7+SE3JS_N+ny!4OAqjT=*4bU5VN)^6aOT}KxjvJCQ;V7ZQA5Un1P*RJwQq_NFh}koKt=5jgSpH*sg-jb4HYuQjZ<dZy+V9S~J2i^D*G=(1fo26gz2&qq2%5WnI&MGOx0cK0)t+*mIgyDH-S!1_aA0T;T!7cyT~}VI@<iHL79OhoJJ}BG`pXG8|VP`M|>n0(#^}T)|MBNYNPjY)6%s-Ou)JyaM=Z$>TRlu1UlxfOzbCz6%%Hi5%{4$*x3v(j3tDvWWz>F6+(zU7Ji7UXI}>7a!{SvvVIpY0pY0p*eTawL6x~VHCe*U=RZAC+$Z6T<bYo%(Jc?lQkn|)}ugW245Ehyy;RKTlYq>JO=oX=m6ApT><$fy^T58e{yJ&O^Bum_tMH7J>Pl){WGWwyPtiWQQYnMt*Y}<YNEuj3gx#Eu9r_oU$(dx^!xrPra%WVu<M~YHUlw$Z5u<LgJ7laPUxLUw}y)u-?ems<vD7vSicj5eaB(Yw!^DbnPS*_#imasntznFv^$pfTd?v&!#lhNnTDN^{GQtti+2sv_aUr&ABU>9kb1L!ubFmR;z@e3K#3}~SHNqHcp(D6b<|pB_H!V(d8?8Mw|sBPnp8dO0ZlxyQvmK9vN!ToSrlf<5!0d1#WXPB;jTK!`cXzBQ3FV<6Htm$yFD`$3PrL43PvCNw$qMQ1`;~B>)D#-B<dD_cOk5>R22;a8fF2P;<3rCew3ZWpBwFwxE1w^@Y`p8I`#}4x(L_WBtkfke=J;Cz+s}T@qH5*c{Vy3v0P>5hSMk`ZM`hv=&3I1As!b0^TnLQ
sqM1gp1}8(Qh>?EA6=GPMf1z}-1s86H*6Awn*4C%MuEI|x6O4^XD-wRpw|T@&r$f>oqbk>`8E^kp{SwBqmUbmBmn2(PS@O^+T7i?nA8hHqWG?r)2kY^BqyPESy-7YEw4Z|-{%e@-1|v(G!ssImj&sWl#o9uEuO&QtBk_VWlC|vib`FIs>!qaX&y;NeQ$-QS&hI)HpX<HGaX@ax0lo)Rw6bosB>r5^HNX_#QI&=w#1sp8SJ=^J^-!B(M@hv2ddPOVVzCkUH5<OjTpYL-Xfr)KVqK_t>I3O9-r$_0#Xy8sQ1nmS1)+ASn-!T4W+h$qsd1br`&dXfa7|^Ym0*Xd((Y-*z<@k>ZRM3(kU9G%9-?jnhZe)COeISzs|{5E_)PC9v(-jRqYdc)11$3frWKAAi5wjPNRf?H?`lYnbizS(<Yu?FAn#w9~#q`)NiypCSzOq0ZE1l%gkUzeIVN&eS>(Ww45whNgi;|mufjRWwqZ=m3qnE@~%Z(1NB7c1Zqvk4j3;I>6)JKtpFo?65*y}phfjY0ZM{x{Qb!8VY>&C*iDTG1^7mGVves)H?2S}Ev`7QRYpv@xwYe1+7r)WSw|8e9~%rQp*t#hs0YpljB}KpN6L39KNaH)cy(JzF)mlI%m5a%;WGa-GYAUO<pKu8ru(lPdDha^80F+@DrCH%q7vmBd8l{2mg=q%_PQlKDhI*XRg7rSzI<=8G{H<~UHiJlMiYJ3mU@KIGgZM(MtPXpgt2}sAjmmt2A=%GJY}gL@3uLnO7YloF9ABB#i%m)#>bd)^iU%~NJny}^<273^_RWFRvOy`KapI;2jF~4F(HBCqxAT*;P(VwYXI$FpbvzaLuxMiQ<sJP-7HCWMzYr)#@iY_IF4E<@p`bq4W*}_5MD2U?Gt-zWKwLDnmfM32?$22t60yvMSoq-06B|+;io2EPbL7x`ejl+!iCa!feDXwkJM0dFH0ys1;qhX_Rdu$Pwo#tSLjAL%`O(jfHL+LG?TBI%OU=Ag72s5
^mhemUO292`ZTdh#NRD;$kRY_-Og3m`_e!dA^Q+|qxNUm(y}6C$AM*pjp{sEQ9ng0GSaB7L{r9w<iJUxxmE;FQ(v5e)={Q@clURP)%E<1b=F?SUlKe<r}$B5<tT`h;c=4}#qAuy^Sik=5szqm>+d+A?)#~ncQes@iDs1{)B@E#i3N|5J20Y`yA}Ak?uf+_etD9hZiAu1TwuDP(+q_-LR%Il;&Vv*@F8LR@JoVt;zF4u#WtxEzouIMX;~^6!?&D4*4%NeASTW2u_N8`l2hklIofOe0MD+s!`eeM4amH}Xtrmk2c@#QO{iLvs9F!)C5?~axTj4B@FAs{z*1JM%Q|q>sv@Ot>)9RS<NW5rJ8GB+3Ev$3I}Z#wgM6V#FGzx?$pH*rgvdKzH88!@Y`LcR6clkg7%Ay>Avr`L&4lxIw!%(hUG<<YX(nwKWKJd?HX+j^;O&Qxb>f4-dXD4Y&ME(>Ajxo6bC|XHCsWE4Vq8(7%Apjdd0-?Qs@viZAy7+lg<565BG*DqccF18JSxK?Hpwj?o8yb}<-MX998Kft*;~vKpttz`+v4NInZ}m|$7)tR*go1sI|4X*Gb&W&p@QkI9)x-Yo&u*m6Z-J(SHu_#vtW021QvznEWk*_dG++>W*s&yDcAfF%#l=?bWyF<hZ=aJpZ)Rlym3n1Cs09<4}9<?USv}`BV#LHC+f;`CZ1HqPE#9f^fq}nNG5Wt>Ix%!fE6d697h6Fk89#917ZEyfuH*tsTiZ>RD11QmD?w!{rw|+v9h-p()d66{?sgZSay>XRzns~*E+@ejUOcfKyuL(s&?~6d7{f{*hl;@$l++I;r6T)-Fy{*!9AzTYh}8j5+qJ<+ZotZP~(cv2V9xPbe?m`G21r*ep82e5%#N8Jj->TL3Z`?62n}rS2^XG%=v)*bh)+`Cldnc;w8Qm2RrI&$2LkTx<ghxEMyN2p3{u@o{b%`N8y`%5AbqPLI~lZsH5Sy&C_~QjY}WxK5qeOZx)YnDaaDlP#VA6
!}q4^DTiS!0|SmbS>vR=6pwx(kaUln?BFJQux%>Q7dBb9<qH?h3M2Dbj@>>wWZuI~{FiIE&#8WHtPVRsTk+E~{wQ)W4QN-KSYj3=$}qfF1vb3B2em6kxF$MB+rZ7My#N|DIOq1bDKY^G000
"""
N8_LOC_IDX_B85 = """
{Wp48S^xk9=GL@E0stWa8~^|S5YJf5-~wv_VqE}uyu50WkkDXV+-K5`6m2`+VqLo`qj>$|95uD%Vs`?=jsX<3?VJhG*}*|f*iK7KH>GU~qC$aZ!?o>_vNyAX+UlJ=dxR_;?<s>IQ3Y1<<7aZ(5d#(v=Amm)JSE}4L>My6fVsZ3RaDV8hcrC2;bHbW6Bp%1B$T@GVBT}`9BWs5UampZhj!-&5|-^3l@?$gFox)?g*`tBBal^f@4h-9YjBk?G~ogg=J#OKON4pIR)`Ny+mqe_NaG*)8<<@*uXrAXkSxj1NV@>QT~$j1#Yzr=AL8?Zc)z(L-0%`cxJ(981<V@1Q#1N;xxXhUZ&hig+G_P1rCP7@w+N<01!5iixR5$~+A=-3uJt!KIvyp;FrCV%P@^#Xn2rg24WUbzZeX5w!Xp4xt9lyw%>N{fij$y|Me<(j<Eky6f4$Uh_0_1F=kS%hkJ_3sh{4qMXlm%-W4@SFXaE2Jk0P0aj`KF500I62>;wP+h^eg&vBYQl0ssI200dcD
"""
N8_ST_LOC_B85 = """
;Q4ilxB&nk5s*TRMI$ag-ya2Vs$|V<)+YI3gOc^JC%kHC$@lM&6F*v&w3kdh8S{8?`yW;`(T-Y+9nB4<{f?9jtqC1A2wDSLLSd^?qQOB41{dt6Y;^+>dPnUOLw9fjd_P4PAur!Y3E#Dwb*8#KDS@S>JcqTP!dYKPggvUZx5^Cv#67v^U;L)4eiq;CRg(}ZFV@&noJ-ybE~l9}_=$3+)c^8`DYN{)S$`s5Fi2Bv$d4Xqd-uf!CHysM)wBvN|M7nYtM%0dwh##DHMT${rC$w>xqgqI$R9UyLHA502@k>CcnoS%IgT}alE<^lk=f^^ivu9<RhgQi8o-Fi#j!P5h))Kg`)NdO2*A^Ft}Wr{@z>gY@!6{Q(vevlrZ3(4X~3)anv6AH@LYRGlSMQh>`(}Gb1K~ZABc~((T8I?Bv)Jp>j@U?IUEY5Q5_#b3F}cks(E!_1ot6W%iiNAK09B;;U&2L2!gXh1F0_KF7?~y7FG`uAjmDxvtd(RQ40hBWF1{0oazU1O$U7b)TiEL^)3nZTQOdOfN9$&_1m6kAobPZAuc^>K#Qf?NdM$mc^RKeDzzEw9)}4+g&vF4cT|nS)D#wHx}aAMPpKvX0!jQ+<A(ELYh+@Jto**W*;S|mXcHhqH6plfG{xGG{;K8o6>s|dLmZKGRIu<|!oQK0izW-oPX|q+detDofz~HZ0z$j{<J~86^H8LzkP0cGQ)b|U3<WkKZGLW!1{UZ%8fm8=7aVD!?3zkssu=g;Gp!8}^`RQByN={zyQn8Z)dmDMDAjj0oM53nqI56}zNm|%+t?6BX}~012HNEEW$w-?oAQK3U>@Xq8?SIGiG!(6!=5gCvkXWQ_qF_XQutF5^%(&n6lv$Y)MieRFU0XHcbS1lFRW{pGW~DE4ip)HMpfP?e)Big&)98Wm_{pUcn1g2ey`?A1=DX*F-YxO<*s^R-d$f;ZI8T=i&;0TNDs-B(abA=o%jTzIa0^S@`W=%cUkUL*-A*zXQTRvv8~RaKh;;Y
*GSL&?m6Iz0r-P~vE=e5AUWV;YiRr`aAGyu^xNw99Marua>HdaM$=Kc+h^KA9MAu)Cv(JrV+P&*woRG5-vWk1vlW1kvFBBjD+>fY4?%(q^zrUq_Cv&X%TT+&#T=U66%DDP2sfPI_>%OVp61_4yQfp&iQZud?4gAQ{N@t!+9Eu>X>zd7!WJ+;4p;pm%O|v6MN*)VoLa1E55}&KnOkI>sKXc%DSZ)Rr+r~_e6I)mP2T6fHUWi(RVMJ3O>2_xOmUD$w_j_g-B>PBLIY2fG2ci7bNBS*Wd}?hF`HXdsNvN0B#=<Zz3_5tVZPI?mgn22NQ<93-Eq-P4)S}8RD4fU{KV@DUoB{f2To+5wd~J?+P5~6rqxp}Q8hr}zztAW!#-!s*MgR2UyYe8?>=wcO2L)*K7_sd3HRphx`ToXq<UJeh>wg!8#CZyeV0GR)j;vh$P4gvB<BCEgP45(_<vaJif3jcar$8L>IL90S?#%mfO4K?yc1KG2h&?yqxdqyMw7N#v?u?OZk;=4aMXTyn?snA{u*ww<&K=}C=rIx=uBq!inTVcSOK=LqS8lD`q)~%g4cf?ODO-OK<)K@9VaL>?PL_r_y23mCTA_(?$l@Y{JDmIm9cJyj@Pc5ohp(9A~;tzJw@C|ok;(F1F9T=3i(+S)B~*gO_N(+#m5v!kwO=^+=CCtEsrqvSFCb36!twP5C*`E{EAJ8cr53>;SgAK4C6n9rVR_u-npWuGJe|!2JLLViYym+nmOb$N<^7vu^>&@G#F-kvWg|kG{6mKeKJZMpeTW)j5{%k{hbiV1UoQe?-OBR7iBS=6nlzwQ-viBqL#Muu@i*KyA53VoBcqC_GGnPX|6Nf{MfFdv`&U&z(YoGmS=Bm+R-2ms;hCVx95&NstB_!h#H<;v6zWD<#pNn_+)FF?I0U}*l8!OrDPE0w*+7_lNd|2LgK6I=vw<j5Nd4dTAwu~hx-Om`%}dNwsW}y`|i!vWrJNzEtJ2kshB5ZeY(xfY{_;|xl(rw
9mu7~g(u(SMhnQbY?tN`JZ4A7&q~S{z{8=R<~dJRb%I9V2{yN-RCtU6yyn1~K@j#{ll$dy6~(SDLiC~AP4b<wI)XAq!#`dk?8aEL_9L8oh^u=Rk@_&a%s&D!3ZktppaX&<r?<B&c>~h!qBm~cBNr%DmZU8Dr#B<S14U1al>gs9t70N{`sh|U_<mf#09Su2cP<c=nD~fH&X_nKVMx+U(*bgF#}9aAWtVIA-+9V-z;Ig}%9L?xuAoh$?7XUOSlp7KY^?3jH<5J)8gNS#CTweamNOkr_JiUkp$7q2F-;DI#>WznY7xK)Cy(5ZAj}su%gx0|9Qn@G4a4LWs%BY0#J&=gvS*6i+nbRNZ8z(De?I-N7AboNCT%dJ|KSn>z8G(%cOMxG_Dh(AS0~@!>UuoRem7Pwup`QqFKXFI4ov88K1PP)x+{Bc=rg+4jkbo9_<8O)+?8X`B>g<Axh3*m`_zVWCsouPu}*1JpUTK8i2o9UGH|AToTC#9tL!H;Mv#U;D9f#oWHG-({P(Lh;sXY0HwJ8fz1x$5pyFP4UPK<V4pnS62^38SW!WfmcZN0xl~2f5+vyR6D|DtD8E4ZZe)wNOTY$Za8)}rsUeB}FCCQw=F+9hK6H%Uz=brh-Y?;HEi$vr_u#ga9X0`JxbvN>qbHY$6^4hx+;e2F`VQ0o@B@)qxA26U{7-HwHBDZXd#0ljXyYw<VPbx*2Jk)Yd224IgWc2{flfeW`HMlL=+XKC6FMLm8ku^WZk<DjoNmLWk@3@dhCJkA~dZ%`ZKbnJ+Je%8J8*l4K$bYKI6<3E>_T=38z=sND!2{=XGozR*`~j%y!nMU3HD*X483wP>f79PwaWqkD#@u_}$E&bMlWOPzCvYADvToInqqvBr)S>B5$v6OUNNOBCCA`51Q~Au6zM!@=hE?%AvYpwK+O)&4#o@G%DeBLgcB-RhW&>$d<~3FJ#hw7DCMWqM9UI`8@p%&KbIS+Q%|+bNO>~jmb-g<H>ai-ji$@J5W!)7h
n?p^j_v%&i{RbCmwqrCI7J#~BZ?vDeH0VrKfIvxTr{G_nEV)wSx(Xs^V5B|m%qLV=dpE)gpq6kWTTq0T7Tk6lCb{|pOOsfQ_7Gd*qm!#?kg6nol7a12q^>6D%3dCG^+@f^iHCPPE&|ksNF3~j<ErHQ)Z^Ei*_7dOhHiQ3u-*b`oAq3pu2t$|$)QMK>DgN;HFhl`kmP_56bDL9(iw6u{2x*vMo=u|Z1hHP=&sw7@%LTuG0mXv&l#Am|1E3(XC!=f0aW6MERUD{J77iD8hC`-atw8`rL3o{O3|1ybcjEDdh3ihzclx`K$*U6TeOCpw+1&7{|!Qjm~aA(>bdfwZ#R>Lh-np@bO&Dd```w)0@Q~9;qdBK#2=?v3Ny*?3F!ggxh-4hWqda+ekI5ccX7rbyFL3-Y5Z4$7jguCL}i}EVa)0)Q=+_{j9{Us>?u-LxcC6*M`RkBJStlpjFH(c7lEmtm3-Vu<_mP2VwLlbO7;j1U2<5!5(Gc-ZlLWuW02ngOf#pzXBqkN{*fqL)t)&Md(XYBySuGckkDdyTY^I}Du7$&8@ShpS-6I$1PMV-1};y`*5*7rTT@ecs@j&%kW<V|<PKWf$az*(4JY)1)xFl0v4uVpw^c7Vzj7K<v4^mKV{60Pue`RvoyqXxuIwdjC)r?Kb`H1#=yRKJa<V`iGZ4=$1-3ah_|Ssb+%v1?^0dtYK<I`^(7wSC<t)<9_!~*iy^KZcnIw4y6&8ai$>*Uj|AeansV2VnJfKjNrQdysnFl*WDS$z~gn_nT#QlkuGcSI96r4~KrXRymjfESZasjycuOxD}+>0{yY6*5vO00x<pj2M{FtKu?Jzz>q!pJWXQx6(xrHVxi8d%y9q1A<h(^+5dAOQrAI~m5;53}qb4t9aOx|;X8kaYs36Em)>4ls`Cu3uTWkrx{anjykr#xhGp%ZA5ml*vg`sySVPW~j8Z>-PGH9?x(4hXFD`pl)l;#sOA}){e5mB||0ADQnNlKF3lZaJsL3Esm(i
&mF6~;l^gP9(_z9!C#TutiyDg+JcV2P*mjte|OMt0f*!NZKp@r@Yjj8EU&CKUJ6>BI=Yrl-Egbp7#a|QFiN;++em~V6!3kfu_5nEKGk{R^H^WoVQ~!v<CdPyHKm5qyWdaSknkoVkOHWW2@cS!`Xa4ppdDa;S95^dsfkNJ*O00ap4Sj!da)pI^ClyMQI=1vx1+;9%*1jnOS`$akU%wS;Fb-qdBzeRqRZ^OK!%vlSJ<(d`)loJ68+B|F)^40F~_K7GZGROJ~`3dDP5aH{Mu1XOzgdTSv$(4qYV|X(j>rHpTDiAO$44{3^00nG-O_$HJrXQlBx;+OkCy!Pm3VuUUSL}r+Ug-tzH_AkFzNAi}lV;(8bbCypfy8i2ScgSC5g{I~Bmj{DiC@%3`x@#8F%LuQPuyh!+0sgiJT~m=eqSSv|jW;GwaEIV9GFL}X3s#`tp2(w|VD(!>(c{Q9NJdk4*R3UF;}1iZzSS}-86GLn{SA(0b2Ja!j&$xo_C-eP8-UlW7&sT=7V+9k=QJo~SQ=GYgmIw^LUQFt6JxJ)_4Bk=3lItzT!@9Vs2#=Kz5D@*$4@7jSc)Vc0Ziro!NVt(t(%g+bp9cXbq3Neu-)sDAUC*`gPgavFauX$i6oX%KCAm}(hnmwcZrhK-i-yB46UjvTh;=;y~Kgyy|^bBe8NMX5+@0i+?usjx{PN-ol0Sz1aK$1{F<`GU;cn8z00q=;ZynQQOm*ENhyiY>06rrI8F}QIVqdt(mw=%V=RhL(|pgXt^@pp^6&*?<CgK0cA5<gQfKQO_Y(lI=%g(*F&SuDLODym+f-}YaOgc7$~!b3&%>K_|27_Y%hP}hmrooa{YJI?;_TgD<?H$Vr94Y-v7pcrmgXcm-tNLoH~9z?o_3oJK=_Q=o>H^;AsZ-I|^&FR*y!AMCO*%(*1p7HBmIDW#lyaj-kaJiig?~h~oPP>tW9aPcbbwyb(@Cx&TIqu8KtT313S(<hp1ozPSJk%Gy`eCx`hms^vS8X51
{&xW$=0X=)oHWe&`TR4wAR;nkHGC}Y^@^R3_Y1!KD@9c+tEI%aF5<0~qqf1!GFdMB%tQ3MTqb+9MiL;Nn<>F1`%LL`gQ&`Xi?2e^X4J3AoC<cMj5uZW4w5IOwn^Z($+u_8B;CK4(elx)$rR#_+wM?EX@HHb@S$3Dvj<ZV&ePkSBP+uL>~k?$V!hy1bjT5t&Gl-3^rY7fIwfgkBu|bcmk>rOwC=VbG}cdvS|>TPfhPbnP7~i8+s~cPOc5Y%+Nr5$hNg<_LR`l`csiM!$Cmw;%;J=s&qJDWuI;mmcd0CnFb)-%w_olxkm?FJkK*nQuD!9)vBkZBiEv5fK2DL2t_zjW6su)6$W*|F%&wPnVz&F5R^wX>v(J+c>>xYNv3HSMtfR4{B4O7mt0Nv9Mt>YXgrCcVmPyQM0!!VzQy1Qp-5A1z8{M0xQL1$;d7(htS+`0`36c^g1G)q{G2WsltOI+<G-Qi}xAE4e(**@wrIoWHs9hkTK5!XP?4~L|jCp$!b{PEjuO&HdM7|wop2x;?S~HkvZjIBY+ukrvfk~@^<NdR>v%t%Na)0w-fyuNwxCkgZAUO41_WkNWBb)5Xsz$JTV-SU)p`J;hHj#hZUQCTVUAJWeV}ytHjZS2gMVl)bh6-o2F75}c0D<<-=wMs;00kr^@<BM3?ZPlD@qQz8@()n<iz&M0frwwW!<Jdxx9mTr$k-|%LEZY_@cDKcqgX+L;s=eM1SWP>yyfC(p4*72j75C#MkYx*xRN#frvBW~W+Vtfo{KGMs);;1GSX7Gu)AA~wHDPC*(oT6$s}Kd6d03JQ6zfSvo7kh7$y!dG&yNF`VWOaz{u#khLIc#A`<do!z<mww&hE9gPp%MuUZa~SiY#^_L2L|Sc~E5&GRS>7SVw=Kjw3}I#&^BEbG15J6AorpbQfv8BLk0{UPXK$1=)aI+0#kNm$!XaBTKdzIUp(1c0UU++Qa+CVfQs&X0Uu@5hN|l;exbaIanYJ|7a&nI#M_#Ypj@9ry}=
sYS^J->Ci*F1}Nv=xus@wU^i5)F(!sR>_otH5Fvobf^{0dB(6d_4MJaf`I|fTOFNcm6%C~>!Z`FJWEeB9Bpv6XU!uY8Bq6!b>Wx2{ERj%(Q@zHc=g2MGIlP`p6tW5(Nxis)>G58FWkh}F2=4L9%UIm2H7cNnGuM#@CAkmTrwnuLRLH*FKeyBt-C~(bdCLUaX7LaoL+oMA7_)kM`Og%hG1}2bCi^l<aQs(YOU4{CJ{g{1*@bI1;jHH`<Pc)TkYe+1a$?{%M&*UbpGdhLcGNiD;#B<?ax6So_N`gxq&?!O6o+=x24gLXQ6!-0S2L&x41Kl@)8Az{<qoIwVIfFL|$n-LQB_3W|gD38p`xjy~WK6TLJW0q4u<+MQ978M@s-PV?#kc8o}$Z{&>XVZ2RaKum|8DAtD8Ot!6M9`HK4!%8a!TWYSzE`vVQbmz1sg5=5(B$GvIKa-AX|h0KHzVPhTW=u4E7Wma&77{jZvg;nN>0_;u%6{S<JHhkS(_|#N~a*6bcCthNUugS9-I3=xp0V=JvXBGCPzrL9WA0Pae$#qYHzx_3(`O<>u9JWW5qeyRvg@d0lPwH7pXthD?4a(9iwU^Ju!1e3c7C<ON*{WzW2`(k&Z9-@ICs`u*X1NB!i@n9K&Efp-lIC37g~#6ZMBhFVZQQwj+D*>72_{gl-7k11hSmy*bl^58t4SjAk7Ui8L{#zH=+w{dmcr%cGbVi4>Ab2(AO>9nNl`&&jRL>Be3{c}5fvcbZ@y|g(76kMG&U~ih2lrnJ3$FS5KN2QUqf{cxBi8a3l~3|dx7dspL&**hBl5zw#o%*w82Vf(oW|MjjeA?a~xkHZLnTQo6s6+MDz$K<wBHo(7LF4zOa#6Gyiz)lPn>2T^r?(Zs3+pV-FGy8)%7UN>BxC`v#$<JG>`IVmAk0OnD*i4yyJH?cyyrvCjRigG$AjX&e<hF*+v@(V=<IH)#p7)l2N)%2C>)a0s$x&Ai8{^vU&Q@M$(LF>#{sb0}Ur`dkj?
j3j51P-uYAk(y;G0k##=KtZA5mPd^P<k{$0R)pp~+m9Ly5F7RFTzG?8-j!{mD+5h0tDhVVTTaOHfngX<au$&v9t7}A+B=+TYcQh|nN(4XS4rK$eN1tWg-{iecfa6$5D5!mzNvLrf--$5HeE%(drV9<$vfGD<qX3hB<@zBy~}gMH>8WJ)XV_MytzJ+PY8b^4VhTkvl<V!fmHy;3Fk?bZk}|WcHe~k-4xi9d81x~i^qZRW8B9k$_PWQFb@}!U(Q*y(7Y>9#fll@=-8{7uNhm@b2|O$`bohh#28ckB~Gkqg258XM!3zzl5u4q3J$29WN_@g%paxqv7YD7?6CsS6w45eKS6;O9~wh6aO&}3UJJ?!DYfRmimYi#q0d|i5?Fo3#pdQ-mAh@fNg2A@+b>A0!=aj}q(P}nfxUXaHTk+8HwzC6!m}hC=ZsU8ova=4`MG~7Q2{54JqXTLYk6T&w)2o{>6f_fP3cP{=fw=Y7L7%;H{#4%u+QKezpSLuYO<d?%GGi`5WRWM#wKu9-oM@$e)UJnsB8`X;La*h=B(3}GZ<JE%Fc+>m^p`$G4hwWO2%?tZ*=k1!+O$`EYkjPYByBqet2Hu)BwFA`=HL!VN2GRV)EubX#jR#f<;%&sjLJHVfb&r`Q8zWj47F}xR>GELKVcOP;H`i0mS59l+UxzcnEXq=mMCyidSz{KJ)n*?gp}c;4};Y42lZM^|`p>BttCIf8Cx93v{jN?X?XB{QP^Gx)h|4a2up&+20*jzVfvr+#5hWk9W~lWZ5EiX(ZIn@LySX!m+}kbbSG5qtWxu(z7JD*)-*~lHz|L8A7fke5>1P$ia6F1vM{gtBvy@rFNC`8b=dVIh#T}G2!PS$p$SzZ&!Y!Vu=Y3#D}BeC$0B6I`Pl>YI4N>svIMlURKQp@#cGd+EbuCcc8vLiZ@Tx#+VP5XP1BMcs<B+loMnm0pEuKyj9;V4pJX8wIroXB8Nm#sXd!E<?cN-%<lx+QD{^I@jG>~S%s~njc34m
^=t`E0cEcw(3J)B@bBCbnnc3ss8~I{?Jn1(<OjMm8UQ$ms@wLZNWh>iE(WXE)xINftmOPIK=aqSDB^qqmFAiDG*xwB^7`|4?>9eWN<IqH0l@RKxCXgm#LCEj+D9{p4(PW7K7OfseDdG?VM{4jV>n{Rc9Z(TR8O%AY5*@Wmf4wRu{dpSMlBn_&zGL9FV?sjX17GDWgA!HJMZmNG<Hq3Y_u=g(at(xNtMrQv9ld&N}?9SP0Y0Rc6~0p;#hP^zi)jt=i6+)oKl}~Z>O&qJA`V-H;KQ$ded@C(Y4-WBDTLml3)^JZ#uMdP7YaAa$7YaE4*3Tg`Z2CsYz7?lp;IkDI*k_Jp@+x+RdI>MyMvlWFf2Pc5+BPsIZb$09*R{6`#fqC9yl>z<ippR9GU$CrG)g_=XaZDbv28UX`I3g7b~_69xelutqGI<t5|BM7_<{FnIS>m}><bta7;5kw9wN;Y>EYEP{A^LOr%sT;7J$L%m78G4Y5mB)Th<2^&}3xs$4#Dg>;TjE}CI5;D-J(vHu|-DfH`fg?KiAt3k0Im(c=ZYle5wIr;nH2qEu$|ou%>P2&wlif$;jS^iMy=>GD3dho{d)X`EwZ@+0I7GwLS1U=Pix2bruar-3bC(a++~kMng_v*&1MIJnlJce+bw`9$eaaP7<wtGF4QNC&-W<7<PA(&xJ_G#s%XC1rNDA=Nd7lQv#e)2jt&@!4-RP6xBsnIQ;&x0}MlL2mW0PD$9dTo1B6<eE_HrbTwc*0{#rhlhsVtL(-DTFEL5uHN`pR9Qw{ErqTt_xBmDy6_1@WH3c^`M4Cy{=nbsqvo{6{q(c(b2(;T=uW&rwUejGi795t+kjRIiULe(NV@^tnx7xSHbT+Qan+67TUDOnB!LVJdq~4?bJFd*IOq7_l2g1MW9fqfZMso~YA9WTT6Lbx9Jr;PDTgcaJ1eW|)VxQbSdYbm&)TT3scH)xby|5}Q6!^y2=E3;Z|s54^G9`de54aJ$M`Nu&TiMXvo4bMt|S
L?&ouM#64Kj_*GL1Gi7SyeD(vDgPV+<a>qU0P_>#cFSXr0P<1%VaD}!U}r`c(iWzCJ@-h2mR;StmgD@sy-H{ggI5nXz)G-*K!lF_y<TnTHj6)=z0+J3E~uj53MGLS$GnJ~s7A4MaN^;Oo1KR}mbU$OfZ_v&T^;`E$-WgjZFO780KVWKG6_XQ-3tInx-)`lUrB#?lRg+9eMkC1ZYQX0!ezc5W^L-49PRJ7R1A{NgP==DV*Q<7AZuNA${{>V#E2I=L2So<Zo{}S-2>>T;6Il779VlhXNtbDG<<yGvnyfM;jV^)dC}bDd2=pmaIiAPF>Uu;$8i@by+#3~-#1CnUH=*daI3|p4K!?pfF~l&8|`pHRs&{o!#7Lj?ckPtYZjxa$sx47@K1*@p#^)ZeBQ^r$e7M6%v*s#PEl@Y!jQO|Ql~15I{nKBhtX&Y1EoNlZWuijKfizm=8#&ehqWMU2|0i*kN<sFcjoo=MGLGRh`I2?pRlBm8k8w~2K9<da`e~dA-SLKQr3{oB`z5MkqJO)s(1)3F@UD06@2>yAf@0{1-!FtLana&4>7s}DxgK|_U~M}EXZm+>D`m-A(k+rmHqC=S@b7~YA(xON<;X|T(&Myb&3YLDonz<7asOTSOrq_z7AYfhK&!A5;4Xy;v8&rSrwA;iUpxn2W}Yr_z&H?^u<>MBJ@eYJYuFFrBd%?qgL`8FBM=Gr0tCVV&f}zckDY)?tL0SP&OP<Zuk_9&^3q-N}jgCnTz!&-)`e2*f{I%IbOemEF;rza9PnHg-LZ3tQgUqEyXG9B(GA!a&F*Dq@my>m^$Z0B_gNt(BVti4QO;mPQlVxl;%nM-tB-lw`Am3T474#$a`!sh#1->FYaqa${BR$-9o^q=RILd`_bgGjQ%N1)!u$m2K$8kp<{$GXU6RC^dB!owjpp~I;!FkxlC^R)9xTu$9dc6TjXGn*zm>cf;$Zd^F1xIN%PbWFYM16Y^1jNdcCQR<sKeSRg_^s*veFHwisI@C6WmE
(2Z`ofp6#p*L_<g(MR2)c8|Rkl1-6hxBIIH3Dc+zz0)ud+tL?&KU;lHz<=M<Zss&j&3Pbh<Ph#kAAuq6A3_-3i<MXFw=CiRvsz|QQ%X-FhjDhw0~Ja6>Dk#4?I)j+G(R@L$nZM2<i)dYW%NeO@-_}px=r{5?39GSvOst;m?gfRHw&42c?mNpl8bCUyK#U6MG*vHlTcFYt#c6%*OGSDtaK>*e07CN>2_B`r?P63!~u~>1WTe=O-)FFoOFz38V+Ew{EGt|Rc#xi<DoyJK7L{sfQVTI#*2)wORW_ICJJ5@Z(QbBH(1KDe=J2!DS{EZbDy4fOSbFYk3n@uZN=7^yx98WH&!=Q|5;<!>No_c%W%D_Z0wzR!@R5qZK!dW*$%{s{vme|BH1#I+Bdp@a`>LhNLe97C+RHBX<E0(HJ8qWE9+rpHFjIL96hj-JQ|8`iObY|`cug~lq~XawINvAEf4k3M!(TMYs;<|9H2a*mlFinQ&Df2B{q`bK4s|haTqh*2XB@}xoVbj8vUO<ZNZdi6eL=#mP3CyX}5S(7(EfZ1GQa_vr+VSHN<eM(SE}GoVnN)y#Pq}p`==nf}om<aKoD__ZmGkc8RMbkD!_L_r)q|sm}N(NHrn?E9OTblch@(dR?0Blu}8w4PTDMamhsu?XwisWM^}vyUPQL?-$wkEKiH;bHAgF{+{mta5}?RBzBOMGE*XaS&QCCp3fLnh}v9Iblj(udeR?M7h{yax<Yddo_+ogc`jJT!n24HUB_luRVxC;1%{V-Ci5-0;0>6V<exa3CNUzymNg62P+;^PiJk_m-*ncM1SFZBNz@~Xt041|Q&Vz2^T~5HSZOXnX(q?!j^CH&L?1u)3|e6j0ZiY%<z6w35I|ZMcdIY4P8gi764~@u@VzI*rc(tg=R7Z&6|PHJG&|xWY}q{A#_`GJq7Mb$<<Yr_aGp@K_?k}SZ7k0FB&jsB14CH3fdYQuoVVP8QU~bBFZi7Dc~&i@hTQlQ7fFqo0de(*AS6m!
aEq1Y<@U!o`^lSzEjr2EoOL}Q`MEdvNF`?0RLvAaX0-}(8d@I2rO8DCHOvNd<?9+XrQ`4_<9Tk_u;Q#1U-{Zlnvmhnu+TVpbpxO5e7G*Bv_nV1mxl)QkKRkvvvA@Ow06L?wU0~<Y}2pYH|dK$rLRk0qM?2!?TM1EFD0%>80n+-APz&YSbTa^rl6~V%}4P^fun6|DB3l5cHM-UzE1@~VO7r?Ms$$ITAd*1=+Q>k=(VA9YkL@=;!DE~EZgrSG9I#8+eFmNT?#|Y)HAXqjqlt1-R>K*s<98S%frPQ%snNUGR238n#0fHcDt+mf;a)~eZ|v?!o?~T<HX=A>2-6Y!L`pZRzeSEUee<VOqZYDFYVB`ls<%F3Ol8zytI2{1q0g+!j%IGg-wYg)l|<68hfzJkiLMxk)poaFj1>Z{TuSC9dQE@$A_QFbF-kVkBOOJdBa+i5j^Rs?e(hBM2~Uk#}>eccD$P(nEV{nKmT;|0?6ZRy&A)xz^Qfs`h-j(sGWx)o07RGlFV=rTLYyEvkS<4(jvyvIj{aBMF;eNuoXgLVz)jRS`!z)-d*+|O?g@?8XEZFamSk@Cc=&ztE;h_@e-(-wg+vL<XRI^l*#qJP3r}{Nik!*y1**QZ#b~*7F*yVk$83+Uq}qkaK8ijYo<!0E-_DB6eRb?=cXG_^gFPtwf&+F2tF|1Wq7Mqs|+W!1<co(ENCKh<DgZ7)35_GM4F>0P?t=80?@%{&uFp+Tt8lI0?7tR!?_`3ITYW*ci_@rLlFwfVdl}sXdBgyXJ83uVM$bXSD+n(FeL;Z;-$V{&`CXY&mo30=u@CHvo!N$v5a_Q-oX)T(P+Tr52N}4)I%L$Rt?c8qXaU+MlW{Naa&Yq{F0yVU-M{@gAh;bKvKjYZ_N3Nzd;)r12~61J3aW!y9oD#nyVu`L^c(V=to}Ru9mnAUDGF}C6=iZC{S&zT7A*0l*RwBE<hC9DI20&4xyc+{uYwn-(qhctA)0h+tUk2aU#f*He8ST*+gLC
qCeiLaBn8a3|~wc?&C94qX8jB*=1Pl<`NOk%e7SJ2tNl_jkU<wVjq;a6?Kbiv{SVdsz!7JS=K4|s+p{AWJI!iMmUZS=5z%sq)bqQ(UR3%QfD8T*IC$Y7c;`mnoxLJ1(>Vh4W677d7|j4)OT;tdS>oZ4T7hr)f1h$v(U~_TvwI2bX%~DYkP?^km-|`_#T{-kkL1tFmG!$sctYOxvQN}8sUA`c?@BRpNZizEViAgFOM9w3n_0=j7qTr!nA+2{Bm+WmwShdqU;|`?WED>Qik<W&~lHu*(1$y`KRys<u5Sb`dG~dtA@T7vTU#YP!sPtcCtJkhg$)9T{9&9XG%hiz%(H2oWv<1_@jh|cTma)m$4uInCK)%6Q79&!MeNgq3Ul<idC}b_F|IfZpCw5C`!M0zB**qHNtdTCuA%^wZcRzk4%A-73;O;08n#~Ek1W^NRTy2w_>88?qi`PN%Qg$7RRKxVlIMA4%apl)Z_k1|IU>2zx9I`yZ#VE-4lhG{3r*K+L$I9$w4vVD=Md<LT%gM5OXsqWcXt<^SZ<0<<jUhPY_B*SH6MHm&%MzU+j?U_jNb?%&=dn9kwc7@oUvvoHzcrfU<A%IzS&QVIBOojSih|BC~*kTSH|KAjwb`%5N&bB8tG}Rg5AtLjF*aLdG1*zuPZPu2#{P4_nqF0sLYVFqI{ii$|y~jJk39&nXRYmwSPDoCemCBqXZNb&jXjU9fqw7N?@>C}Z#Y=+RI)1@@?}pZ{5D6{t`%1P+)iF_lD*JGzCjTBZ%D_8G6~rdjJAk$8Y1@Sa4M3LlRU2Pq3+VFw*UD~E^bFc3QuKJRmT#te!?EtI+gp6N3p>;d`%!XHU24{b+GLkYy07B28jatP+xLnl_de^@z?0QXEswFUt8B}E`TP`s4J>3W;rD#;#ch9vax#*2<x`mikCMJ$m#^zDF-g9PH9fGcDvGT{Gm<-A2ujLPqODCtM<USBOW14z0mjg9<je67%tQrr$fR2k{=Ph~o8!2gLw@kic5
^%7tqX5w*)6`}{QJBFomKsPY?>lo^s!M*JU^w4Vpc0~qGcAx;w`gGkg$`r&pq5bQ+_i%08^8yY~9bJp_tfAj{DR`Bm^t;E6SolWK%2z!N|DaT8`|sP-;WB0m5C2MSRRdCUy$FUxoOED_tiq5lVwq9Ab>|cF?SoicH|t-$HZc+Utdu#{6B*i~1V&guj7yQl4g6C~?VqF71=R?N&k=}Su8=vGOzBLVMWWpfJ(8nX5BO<7+UuGA1^2dPsyd?McWNA-v&T@(O~=P2TfEdhR|je82<9C3+6Vp4;u{KYz{Oqb0^<!l3^(JcdNdZFOBzJ!-}_R2tY_g~f$1379&vDs`hDGlTWF-3MlnDF1VXF~4t&mwoDm9(9o-CAqVwqMn^}67VZt9_V&N!e@e9W5;-o$6UHsq1c3vmZCpS-ip-4HR09^cc9OIW5rbSzydLVVa*I<n~0oC%NZ4zP}h7RdedYgT65%BKSd!<lmYlU=3UGJgIP(;=+Ds)zkT_#l5V@$bt;(hyO!uOaelD0vNdq*-@yfqJ}jeH0;hWJs?UiITC#U2Bh&!e_@Rn!~_4Z_v<oMB)fsb}BU<$$TB$w1=qNiKY19>&UOWS=<C=wbu`8A}XPeJcQ9l0LZFlDwJq!mCRDydh0?%B0mf#I3KJl;C(+g@BQSg29D8Y&IZ=YI8c=y%QhGv?(=t-O@@*vY0nnKePWpSgsCU%mj(W(_EC_X(K1=yS_CA?kU_~s-9xe*!BA5aqK<nPh`PskhZ4^cq*?)P*X;`A)^{My$(Bxc_OqV{)9`{h(_cnEc#@4J#D3;k|hY}$+)7iUVz}s0uVuHMMH&Ov8}CIJNOkr5BLu_H3D8@P$YgFH2Y3fHb|S91k-ht<F>f9#O@bi_J_&YuUV{7tntNvrl2Pv<CGAN*fgSxcg2AK!x;}6h%(n8?<dOl+=u`BLKz*=<lXM>qPrB9fp9CCl^wg*f(#UP`T!4gy8r7Ver9ui%IlvYa)l%i0mY(2i}`P*zAk`x%&r#d
;WZ`^pO;vnb&xDN>=>Q<1nzUQkt8;E?0%4k&T_E<(ApWXI|{2mao?VUdvtA_F)T7xG=$aC;F1J1s%<JeGvm>PHuT~d?n@MRT!x&bKe4Op3D2xXC;Mp5@FXK8EQqe06E6JQ0r&8aG&K&e0!{LC^asWJBurjem#)3#zLP-Unm<;i+;FBZ$y%Kog(RV2n0)Rym#JgLB1r$Pzh-6dOb-3SNVS7pfQQgil5g)0jrMmHf}&J{d0mY0^bYhF$6is6E`+VWq6gZ0FO1<Sjil(e>+4@8D=BXAR-zQ^Wgfyr=Q=g-<JEznl`!GtS^i^v0{HMJfE6TA00rs;kZ}NhDhIU}q-QrQ?vtWE7kc;kjZ$dV&@pcSOI$}AkCNJq(#-6{Cv{q&MEjM%k%(QF8wL(MOS}bHAmeVC#&GI0XKj0YGRfa9omjHgwffIcw*z}m`=QXK;lz*HZXh>$Ed>(-Sxs>p$3d~sIQMxk$s1C6K!C)&7*ii>*QCi0(g3<6{3~q>wLb{JI9e$Vpmie-uRk&hO*Qb!ZNF7;eAYr!d{X}yx9uf#F$TQvG)xTiXh6}3ImiQe?82#`{`ak#+p?5Xi>6swvdbXwYJ3R2q$7|@$7|w+8Xq{O&dA9d8<T$v0A|06wY?zK&lu}Y8p%Cv24O?jCW4X&uVTv!ELR8`l4cAOT0uk*^tB}ZAarC_U;MCVFUyhn9MhS0xsVqaH&O|}-(x%S$k1**v0v9j!<?29*mLJCHOd7PIZ;9{pG;dGLFoWC$SQR?T2@XrTUziOq+1+^D0g#=64q&J=cqa|IOynUF^nA4rhOiA@I<(`HIFJNr2NPnmK_zW9j&9x$6}Kq>9x4T2ccLL-sv{L0x2luYPV57+rtkouL^-PREz89A%Q4obBDU{Dz=++1RL^OM}C~V%M|$5;CXM_p7U^Tm?CR>7C^^*S^Ngmj46(eRWvOrMZKTC*xx~^W7YIvyi|sZisMF6RIW3#{VJy6{+{}cM=(ZjpYV$I&2&4DdInOpCY551
LZS-52>%p1eokq8Rm_~y2Xll5-0wFJKcXOhc7qIWvFT6miyXs(RL^v8XIlHya?d|+>81%G*^A!=9k6HEkbiG`2WX(AX}l>zuLEBzR}^B7F3)l<^?4sNIUm%cO4$Aw&?LV{%>92N)Rg&iGL~I=_tIdTg9zq_I49Vv+aEf1NsUFEYxM`<KL*bAu6sX>k8J<Q*Ny9>{h^18Ds?a(?>@QlqIe+W_Q>mKNk&!=$OZc{!j7Uq!Xz1$m{l1FIy`!cn=<*V{&jaqridS1FO-fRTQ2ye;40Nv2_SsdF|;&(b1|lLjEtQ?+X+dMCdk2)y@LK|oprF=r`E{Pj9OYE)3J!5qlyg!S2Qb8z&c%$oDgytKCU|rOmx1lMBnzr(?6#!U-UbQeV-en)H~;1%#i)9yMVOhoKJyG&G=me0EASbvd<cS-cfbtd|b({hIvSCMX$dl<X|2A`dJGz@LW>LS)nSC3K-s@*Z-04inHVZ?qq(mvt$CGk2sM%u1e-5UET%3%gjiM(+Z}P*vLj|*2=h$*7-nVd+H#ZFu@UO6D&-hWEGzM%bYKXb8d~krKWlJ2vu<p8Z_U@X5NX^E`ZWl+xmhq`o)rA4<#&#2#qjc>OMqugvusZdb>nzBjMN~lc_NEmAMyOnmWIkD<~d8_!ZQ~mUT?qb4A`ZNY#W(TvA%=>-xwWSSKX&bY<NZD1!jU1-)dGksB2jQfXLFoK0gC2#yzBHTy)8&&edCewUf0;vDKYJWCoyO<k>h`QI;P=F*^=>+S6fWith$W2DEj-}44*yo60t29l%u@|DT8fYKeEIU&>{XO13MWQw0vjY&$a1dx@X-=X`wX^LmINuLVQofKC0cx#YGI!Q^>z)PcSkQ3c-q3aczK3__EJ1O~on8sOwoNe^0Imp;JdOs=ItZh$3m159_*Z?d`Ew$Qo-7dV6*;-c^LW$KyCnk77DMHgatpqz*)B;6<V>99#DI^m^8pn8(ahVS3+lFF*Fms<%y!7&AF=?{@EDJtSfj@Ds|3c<q
%s|h{ZxdXpZ-X`;FDf!Zo<j4E;;P^2HK-gyZ%1Nsskz?vSikKjhFx+AUGnKICfwbl2VeQ&9ur*j^zq?Zcs%wdX2pVv#&vIo@})9P<@SZ$Hx+ZBe*wjln0U>-BVW<m7<5ci#WtO>6y$iAN%6V65Asy1Kt9%MV)760Gox|&sO3&(ymCADq6@xZbDJuF`I`w~Yz9x!R?Dcc$t%(`?t~~RLEcHmBOX$4_y&RtgMT<z;{+)p(I2<Wjpr8-(K4G|$qH9Pu)eHMN?npW9XYP=G?8WRtA6FzESFj|Cw&loi4h`>)s-3qQVf1u==+k>7q3-N|J({9tdkWWzb$lOgTsDN`ei5{$Ub~Tm@DVe)*N*|>0BGBjG%CooH0D)Q+FW(k=3KS3d2{0+)=9;Wofp$Ib$3L5LhyE6gpQ@_;;H9-XTXLI`G-*zaz)Z8Qbv=f83TBH=+|q36uwUwC{G62Y3aHk@L!M7n)5N^pL_jP<Sm5tWc9;R!lU^=DmlK{0QtDo{9JoPxgst4M5(APeW`Z1ksWzqWq1637)kiouX|%;6{vTgQJNhy7Y7av+Y6{dG=PaS`<~t=XC}lL)d%?5J`rBWRT!2mkgPxpc1uvY>h&}-9C~bSu?%ceNYU^8su<@#tANb@JB=)v%vAc4t=9GcMWlSHsE5PD^t);H7T`MN!C4|J^*yjXP9SgZssYk`mJ&yuWoCccId{p>^hBzdzIYfSQk&?P`_;EpzIIz)W32lZ}&nQNZ7>AJMFepn0l`Y1nI&<cQs5g*HI)Pz<nd51fs`GP8<jsxLCN(dc`PjQ1KHu)Som9-^0DjgwK_luqOrW$6DFjSsX`7kL}Yc9&JSTZj)65=FNBJn0OTC>GUqL7YFxJA?nSpTkt#&nlpmlzbOVLfLZzV)Mbt({1w(cmFhE608Y5rT)ROT*g0=tLkB#>n&B}AC=1$k4-j@3_}yk)NZf@D9T&NUHugC#D|%#MXOWnMuk|?5+^>z`^J%?;IF!oG!bho}5;!l^FxbK!
%I1$rgrRM~d-b-No`@U==ri_h&qGH~<Z2AQpWC&8VOOP|M8Qh6Ygy}|!E14;LZZF`BtZsBFX&aZg;f+MEG;A{BG$fk)dXRe&KLRczl>^@@^!9aUCglilA3WC-m6U^8UukYfK8i=yX*+@$XIS@A?O{r;0iA7IycBL%a8)Uc#x~D*U$|-QTa6;U_MNmNxW=-n-=3VB_D7-SW&FZ4Qw;s+JJ}Pn!ZXymtm3dv>20d-h=&p(qRq}fyWU=$p|j$ZdpHvF9s`xl#6>hD;aAM?HKi2?IWUc_}d-(18p9t$GW6>Er8D^+Oc&@Nh_vQ$puDDn~y^eOyKR-^a#*9y@@HZHzTRy&J`Zera^VU=>z+_-eWNxi;m=MXf&y^)n5pkXqdRB4&76L{`EYW>d5^40)13c3=A3;I*L{;$J>Lb!w|ecEwPPc1LH=2<*d}$n0QzU{T7$6^DBEE2PkA$xocjA-=<bQp6duAG}aUY(;Mixm{9M}ct5u*`&*tuYJ$7#@ht=pG|!H$?N9esrDZ>mHH6Qr3HX4Cwi)~jS{f6z@E1&>0v!h<`m*Fl`Cp(bOD2O2D=gbKFN2{iUT@?8xqqikZ3OD}Oj(Y}zW#DmaOSTf@c<sh&;-7^qNB^F1;dmCAsXh3R5b%NF}T~)*PWCl%+=~CTwT;I*wwj$maEDu|HQ52)qWrvFokvQt2X&k0(H)`qoXaHfh9ONwjXhwa~g8+N{iXJ?d$G$P?ukp%oJ#?8MKnBTh4<WtR!(96$+VQ8std(Met!b!J<TccP!@||3gs2c(PMq)S9J|=TsZ!!c|N1T6FS4AUB}WT%Eh=miDIBvr+}CoUe-YUW2)|pqb!Mni`N_-fJ?xRptV6!&3H)Hb0qf<zGxThyDU2@ZEm$GzuSd9Nhb}sn7$WFHw>U^>$9dcF?}n(Kf45L+RN|PO_wvQ+-6$soW64-)Uj156Xmf%E2$!kBq5&_@FTFgD3Y*sdPR9qE+MmBn+StQ#U{!_)*<5auMn|7S^}CybND0
=w=E02=Q0!CzYE;UgdB8vvaC|=Rl6%kkAajr61=rJ{b^*Oql0YW);0#j&6KnB!G(rjKrvbJhz7tP4|HH(N`lTN-6cy-eW=s0RuQmB0bzWHic<VS{S2jN(e(m-mf_#Us&gHxzLpI-X3{-tSdEZ><f^xP){-`hneHq^fyZ{1m{qghQ2fa!9Z+W$tvoZB~buPNXM2Lt+SHP&BDsRD+JYV{^{<g4qakTH{~RB`s|<Do8PeHC1&SOIC6YxWsA8mHRB%}?^R({-v!84Um?D|?L}BCG?h$rW<DnDUy~S%{^0(lzRnf=ipalxmZI3*rnvU>NLnmbkIyeXOmmWgIx_)u1*&_qweUsa9<PHVf=dqYU_E4XxQn_FdEK9MT4VUdT$2HVP1#)-&A5r|MIdlAj^wzFp@A9JP=PqBCFhgLR&!RdiH7%HW0Ia_XTbH@2&ww=uV~L0EP$<=v@D2c<?3?#I;~6l!OLqrZF0BQcr<ja*zz%hAB=(2Gtsz+>w<kzRn|<k%NiJPMTS&07kbAXPv#Km83HYJ;Y>JEwZk0F_e_1Bm!Xhyf|qsMR2K%jj!e&=EaOU94fG|VDdZ`@A>cJq=oVM76zByC!TV3IftT}B<560{A~9W5O(HY8pv5)D)d%7=F?|T5@j*GPlvQ&Pa6A(y44p<4IH))XSigKx^jQpIf<+tzx5DLbd`rYT3-3xROg@vKzP?Od3M$Q1W(pRKVcPIsgPsB=4WDk%aR>#={gZ~<5H-sJX&@@il$?{=3QHNI1C!y^*nScKIuf6+=J-6O%&Q9}Ucj=>xf2{go6gf$zU?X}ytZQhqbM}*r?0E+EH&|C2*BJ)&r3{W%uUV1zf~lmKMk9+WiI*8<JTNHE2`D5nYf!Gw_>m(%x)crC(4i(+nh(sFLd3Nr~MJ(o7hi)>2++`B$*TZYe^B0JvHF;UswAHZ|1VNSG95~d0Bi4Qc3-}J`Z8#(Yq<#x!IXOCnv5Ho-k~YT`5nzs@b*e@Y1ZOT$^@xyg)0+>8g^j
y(3d}Sdt_jDhRPq)W%8%>Gi+ttfY!v!W4)#bLWn?!PXScnY^4d28OWLAH|m-RDHxARC}b3+;Oe<By!B;uX&JJNm1Hqgx+0|q<Zc(T9`ik!V?5$g&Knjb38+-CLVoJB^M-I^^lW4ik^USrH8YqNn2lg(gO7Z3kX7q(!2mV0MT<}d{zZ=JsL2|4`*+F`FJbLr2UY%!~SthLZ|D6biGP)it2t0&KBUrW`PK;TCeuFYly`>;YI8;1lRiNRz+0r#I0r&5PIvE{Z?SX#BAC#T|1sx<{0d!=axx`dMke8i2kU{03tE#=I<C=$6-f%p+vcIRby;;u#6aN+#E{pkA##Xc)WwhbdtKd-#U4<y&ECZ2seME9nG>its7^c-V5wcmX(y=C2k|*XElve<v3ok!t(`#4O4cm%F~9njwf-!!LDYiW1(CbHP^L!8rq|C&wLCtoqGJ|Cd`Jzt|oZSC-Cl5+zCD;91i)*@4&Q%b;ZGXwf_>94>hPSHz$Q-UoS<N6D^rBat_Ni>@q`=Gi7skAVwQN&@$0yAng1N^Xx<!$uG6edYv0_kJWk^+c%WSLq`Kiprm~S1Z30z{jP=u^)B+vFVn!+1NEL`NI^Aw6DQsqDOZy^`mTA{{4sx3Q@9Y1BDa$=J@3&8MP7!s$IZAm7pD2WN*CYXsscH-heH0HoIk@e$q<<Y?zYkH>eoaOh||pMcuIH-+Jg2WL=$~1jC-=f$tkt5v+%-R&K1vF5-QN`9b(B!lCrN7hkPP22X5MTPpN$S1TUC*{k+B_)ptDV9C^X5Z|C9huj#e;DRNUcCfS~xXX*EM9kqhTLQE#2F2}d9Q^SbkbTiuo!fPwbtN^(FkWU(%&hbc2D>K2Vc`fGG^*ID?d_%tt-~F-ffRDi_{hmk;U7T=68Ynq)mnA=6h0r3gem66mj_65~({DIIgNIU!K&03H&43>IP64lE(H!l2%Qead#qw*NxHx_~C8EdV$a+Go7zowi_%{J{9oeCuPbM#pdGPQ;3Ef{8@%*L#
okpB6lv(zj3GhhXO>l*jpoXDr8&gua?lOSFPEtB^GuFtjOfO|)7q(Upc}tKfnha~AGsCe{rRjn8W{n{A3Sp8`rJ8gu`mDyt_GKhel6+_~7=8yT(?*o9x1Ezy%ubBLsr!(xm(kU3kq3Ru8U=XfSx4_N<8ReA{4`ltwSn?NTr&){Ijv;Sycj@M%>6K82HUzVSB5F=kH5n%N6)yF0<t_5tCoLRt!rI&f@iIvuAr=t#;0af2&AJRzj{Pk5&57#`FiFHPk{Iji7rzA7rA*(!;?LtLsf#kL9~cG+BadTo^t#)uIR2rg&)R-UV^c+u+v-1EG2eVGM-BoBF5p(%Iwq*V3{n1M+l9*9s``0m7T`Ac+|Z#PCw&T)sHUikT7YC*^R`D)Sv^is;17k?f#Dxr+9^z*SbmDt+U&LdJhh@V27w_<Fl0CczqTDr;}l?1kN>Vgdt<He>S`2;|90w^uI~%=#s7wswPky1p70kHV(+Rbu1GJjpSJ4y<_X(7cb0R&|9<s^v4P?zm!dMn%&)o0J-R?Si+>dqe3?nNnOFVkJwl}QM|)tnz&S+WqA(>4T$OItH8fsP@X%FWK3^VoFfCP#{FCjKlhXQSAoX5seX@2)kIx=mUO1(>?w{fEa%My5#T&JC}IBMnN3sA2Qo%=NnL(8g1-qG^)s5ybm*WPIs!-B_AjS+gF2@uC1U(HhiV3`iR;~D{fs*1*_3yj8%p~DiV9$Vun;c+&e{m^<dENs^dkyV-B*esJN~M2MBK%WAVG5sagOWJr0AGo%Du=DC@TNd|Kv%WB$GnADoWu`IwJJ(Xu5`gk_JJICQ5i5*1$i0xROOJOuR9HL*-CU+JHudM$#3{XSJA|H0t<{?F0Pj?_Z4qg7gv;9h^qv-vtIRPA{ElZXU%oiM_Amw%1g&ZaAtz%W?H6LDEIx?*zAJSu7gkf|fELGK+O9_~KK6&7QpBtvga3#KSw^!$YVoRe%V~rhB`hH^nXThbr_!S|=zH>hc>y7kc8ebZ*PvxwW18
$J;?U(877h*Vs4QhOKS?N6W*pw}zG4f(m+2JW^QO?S0M!(TAJ#MSAb(hf5UClIVSI{oDja3tc&lY$GwNNNOCrwgd*AsJ(sFc_S2%QSSCcgMp2r+qVi)f~Lm-5uj&$`>zuBDPJrzWpPl}$dIJ$c=O*#FpNoYW3}J%^bPWs<l+JFs)*W>s=HQCbmwo8B(WYB<yjy~QYnJ4f=(*5+zVb=DsQc7rP)^$mvB*pl5$1u;8gHu?k@UTN|%XqmZ&@zVS@{h4XE2OcgH52p*ss>;}SWJ42O63O&fOBqV{*R*dodtbG;dA3b~NJ2p?_l*(TYX)+N6B8HYAtXlb2FQ^tUOTbaX&<G-c9=(@Ocln=QtfWj0#psYgzETX*PI_ARapTi<Le<4~gx5VBQ*ChLA^fsJ3#P3Uhq4S1##bC+3Lb3!}a@bF6Jx{U~%&czq+A6ve0>8Qv?@g{lgZcYx2g-nlu<*tAzb<-$^S(L6=pW-_KbmUu|NM9*|BfViXZviI|Do-GkwK%C(FZht4th-nGNp}7r7!j&l7A&{&b$UfXAc_3{xgU)8ldYxP1V+<%L%?~ipZajsdR9YcrytB6-bZCJkUjg6-~(JE=6?mT;(H6i8lo0M;^UbG=cZl)w8RNI6U_Ir3PS*HVI7}U|C8bQ<5rx%afC|dH-a-Eos&WRJ$$JP4Xkoyj&_TxqnYMU+6vhWpZKAJ?Ov~wo$^DAzKEM?D_;xC@K62in_Mr`ycd-gH*a}M42Q}>7ye6;VygtJrl-xq7}d>1=F<tlbM4`Aw3-1>IoTC9cVl$l#_o!sYk6*!+jpnlCR9iwD7GLI>$^e#t~o#4b6Kvet@~SYW4V1LYiVLd6M5j)RAjF+eQ9}o3qq{^jay43_I_lHdu;%)wZbUM<)1b7rm9*b%!^x9aMB{7M~YfFtx<-{9xPoNE@zWYafvzWp^jm#Lxw6;sf-0_p9?a#o3s-{+7TG7vsK|q3kFPu>mvr{*$U3!xh6#;uwULnX}wM3bv~SICwl4
t%s8edze<aKia?A%9)Dzul<@aeF(`z6=-=Am?a&tTN6lKCc?NTJz$HM{5DYPiIzvbHJq*OfWE=*KrCMMavj{^7-m{GHidV4nME;QFm=BbR?4%hp$xB#Hq<Df-=T4S`R7dk(r5!9^3J`S+I4{BZxzQ<Vp|!6h%BYMyX}vBXJt7Da)S_BXkg@jYdT`q_SoQ%FTmw-Y-7fYM?-AJ?rZ39sH(-%5O-A?4`Ifjcgqd>h5EkSWekJnj8bMF&$mj=!v%Ai^A`ECa3n7nMG{<iVT=fQr=CmUQ_~K6Y{p)t`|$Ko=Ndj6OVsbdzv^dvh!~N*M&izSQmrH&IpmZ;`!lG!U;~uDKKbJ}g{g}4LTYFz>y-S&$Nm^)P1@M@mVBj71;Nw`rpB7v1$-c0h0MH}?M7beW!a$gb_RW7kJk|d+}a9#9e8l-PN2l44ceHJJaW_Jo`a$Kel=Ik9OE*C#ow|%bt4yBwTaMXliK~F>>ogxp;b0><mc;M2rV$vHJ(4*oSN9b08ixiSqVhNvH5I1Y<1yb{g)K<P3-ZVWyvPUpa>Ps0N~i{VVPl#+zkeU@0%5?#;hVV*2>+k<QngikrJk2_{rXBM32F_S47m&QS#DMz@77jb>fP}yXm1nr4vwv#rEfu^Vf*CX3GAn29blC2=WJ=6%G@)9B+TVWcQEfP}3^yRu(*^w>z+n5%6jj4$AbQSC}TgW=eCVyglDBczkrdXX$t&MZh$feRa@K+9RU!+Xgg+{PU%sy6vFBj7}h3xM{)9Gyx9Vse1?G$AKEquik~#_=w<;Qwth?M-Aa(;7K5Wl<xoTtV|g${FeCVK>oS%#Z$XnB*V`XgHWsl*b39NB$I(8HJ0I@2~8tRieAM|7@$=bpzBC(9F<h++0)i@{Xf<5d5Z1kg{yIpbNfG=FvR#ne}mseU}b@t5GR+BgEohTjVlGz-mGAwPkGV#fUKH2c&52fS^YEv=fc?6;uda&V{nqZnv?f=%r}-#4c4_M`IGZIYm`ufOux;*%<fZk
t70-#kF0!`%P-|CO=&>(q2w+IMCG{NF;c9cQ>i!Tbo<DJe~-IbWfq|?+mlc`>1QUX-<i0-7&3TbW0D)w{ehKFjSrG`)`r0ZCbs<N>LM;7V6`j4MD+1elfgO>WR+<OK1bbIPq}}OcL;I$su}Cnp#gsFPi_pMl7uFP!KYSxVWXmLD+_iaDG}u7*Iz?X{(*DUm+@V}HaBn))~a8Ib-1>CasQN7&hQ}Vuv*rt4$4*;nS;96+kR8u8*aNRoTjM5>~cbW2djvH;>t66jt5jYnW3Ei;Bz#SECJ$(d}c|dmj7?~aKVi41Zvr?<=IUsy0+pPgBfV?pQV!v=rDXJ=jLN+`*{-RUqWFZOC;M7)<E>~Xw%UDs!c2yOMZ#J%3mvX9D;$}1m*}_l#eH}+nvdF!MvvHV0LdUf);b3R~-SPEh?#?QO5$0*!f0Jz>r%WkGw^FT(3qK%j|Gf$iTzabqKi9wiUwU1DQ_kQ@hVFn#a(L8*;Ed!L6eWsiAvF<=nf^y<*;`kcgQi(s=Fj)<3$HLF?mG3<UCklyc)O%n0u>LG^foas74MTq{{8kE_7GtY+C)*KJtQ_^5_-fdTrt41Ioi2X9Q|m#{o4wLZU)iy(G2`-JULU`bn2KHY@U8;rOe>G`c?7{S7d1J<Z@(gk3*W!X<59cYUqcgfhJrNNSDCQalE=&$@Pq|2&jdk>h@yFzq_h95kM!jeyFh`A*+k(NqRw7X>>{{Nx;^Cr2DW$MClNA<3k^9*3k1J_t$7M|j<61@|)(G2YZLM8nYHvV#VUl=VU@do7i2WG%rhr@dikJ^p>_Ng?JbjDG?q2BYdtJGrPKmLYs=r%BHHP=Pn<8ghEd@lg+gFUpmd1;BqJ4ot%k*ZY?0O?T-{RX{DTi)iucd?KDRh)*gEkTkcIg|AJT7##~xsf!DV>KG~*FDbUL4?PlSaQ3=vj%P3UkPR|bjN;f<mZ^h!mgIji|-9$F{j6*PlxazXm})s2)+HnfB>7<A?11p(OKg}={JvwEYAbB
!yy!U2SaK(i@Al$Hx4wuAg7s|bH~20_DH^GN@!yn+;LS4{Q$5Up_>>Z2dQ$_ZI$>e=UD4LWIy7rv%}>Ug{Hj%+{wD<A2j^xz~%*`l_?4~eFT?tUc=Tf3ka-TsN;Q>#PIv?kpAoNwWz?t>$k|YRgb=M`?{<3<*@^r5~s#z#;0KXOsY^C7#xH3@^>BPaj%?Sgj|5=A?<pJ<VY=$AYvFV!KZFx;yMxvPb-FWIB8Wro|T$$|NTp&a40s}_m9qIHUHxUl!92EdG)+^bjg-6zTU#M#7*TKHb3EF3g#&0J-VULp<S)gAGoz&5kb0Rn&!xcNHR64UwcWoJ_t|+(d;bi=#9J4N(`br(72;1I0}o%MPFpkrX}`?g>~tMGk@FYj-kgc`gNJ<sUTQSV7Tl`tNpsNiXn6*y0rVte$u>9ZP8sD3=u=c?6rcPv=a>yvK#&pB66So<#_nVI%J{-r19sDW@X&aW4dZHBY@H_jXD`&ei=3`Wu^m<z8NuKV&bdc`ffJ%8(d?L3GgLf%Dou5UtkX^&@2tgV^1sOKKIHw#I_&tl^8L~1^Z5-TmhQ^n64Tx4woXj>dQK#Ruug9UTbN!UOe`{M8^6xb?Buxr$UCaq%$~GLV#BNctpEPvHs9-H)4%Dgu29x(+B(Uq5F<P=&Z?g$igxCVKesoTD)Hum56(1qw0Bb$6iBmwhEV0P$a+hAk5}mVA?!H#juNG>RRK^rU*L-szui*rH6qyhaHq^Xnjh}X+drKK1gk*>5?OcD4(I>c5;!%eiK8F-PhpvUF+rF)sx@KStdWa5c=Awo}bb8sd=#VAc^el?es{GV8^bYxL{@%|AVfK&F?%m*i*_YDb^;w0<+6qJ;0TCk@1yksd)j-#<m-<Q>8HTKZSbHa^DvuqjJg_!941+cPd;5IJt^y)!OH8DLbKWwB(k0p*EQnzlB%`2G!WB`>7DJno5~nPR(H{-Xb<DWwj8QqWb5sG0PoXK<p#A^7Vz11VDoZ1MjceRCS|wpO6*r_#!T5
1SQ+V%!;@-Ei*toIV4-;7xNOtO62E2>OfY_Yd=oJ3FGE|^#uIIPudOPem<m;YcS=2I4dLA{@+2F>R4!9Wi-R)L$C;*$@dj{`hIiauUhh?3I|YX%6Z*X2_U4ae{@U<F4B5(Kirf|ZlFMka$E3B9gLqxf<7^Z=Q^VEXR9tE3jf>FI9Ug`;hB!RV0I`2dWTDyVWQl{OXy=9hw(1Op5cTSn3G=Na=F+LdQguhe2}^$a=jRFdp|sLQ`*_8Ehz?P$Q=jd0en6`_2=b!jr;#@4AgyJ3oYHP1h-UDDRlGZGO%~Sg_+dC6EljGGUfpm6{JEXZRqM2Xde>znvfHw#$KOyZLKG$%$10Sz4KE|%NLq}Y|82!G~GrDOoMcnIKYBN?&Nbv1u;byOV4F3D+cN}j;-!V4>>?LQ_G4t5ca&Z#$AAj{MKSdUjnUqvHPeu;a*K+8xF_hF70pBVm5rv0hf#L-MuJ!e_*^i#DHcSm@q44{(?_#u8WjI&rTU0a$P4%uXxOhQ%dIu4M&s9Upq0kPwG=aIf_Ck77DnIQMS=F;&dz0u8G$=#`sw<$UV!t9DU@F<f6wRsqTYlnf8}8H}`NULF6%4=TmU<fDv@3Wm`T(-zHMee3;TFvB43QFc<#yv_R!f88+A43>)jido<vaN@tc9g_BB~e-EDUT_`wC=MHoGk33lkk6`S3hYRa~{?6Q@fO9!jw42Wt_zMWER3Nera?tGKE_RTkPeBE&P3N+nk>3BxUN}!+k&xKAxxhP2Tgwa!z9kUP66D|YIGGN%sB6xEuF}f3$T{_OSx$oF!{IiTb`Oc1CBcozk{?S>OgniM3lA2eFBz};K<vUnB*^SqZiJj&biEjw;NhDKz6ppdUAlJ)2{uT~U7BSajk<k$8KLS6+*&;014-P0K6OdqXEm<GZ0AEPq#_3JU8W^sNLk3-ezKx}iP3ir%`rEHkU8#qnC2@n8P;!;3E^AHeROW7>^bgV8*-Sli4~qATmK_s-$E&$S>(YM2-0qrS@}wR
wjC$+2Mmy$tA^JbU>rZW7#C8vfD64{TD>tH!e@x<fpvx$E1Up6X^S5Ftt*jra^YLcZm?=LFN{_gcaJvaOsoW`w!>%uSzVWZ!XPm{Fi|((-f;x7wr>$1oD<%^J3E)i?mz}$%Y1W^qC3inNgvW~I20o~Df-FDOSM8$P5;SMqoEuoicVWNFWtOE;}}BEM+Ux)t8ToB+!W*q0$yD{CXDgncH6!I+A_r6s#f9SSRX`QjIwy&Y`0>+ryO$+t_+c%j#R?@v1S1$m%(|rvVZC(Ll|GD6$GI=gd!xzm7F6Xc5PBzMcA58TfF_?pT`hF0qDBt7^6LJ#8aOR1%GhyrcJYD9f(#el~<8}vp?wJ?2!TJ1(#DNRBp`~%7f_OQcn)M^KnI0NRmNW2z*-HJ3kF%Y%0ZL1D=e(KDJ~xv`;|tV!K<3J`ZqHUlo6lyuw5Nyiyy3D8z2ox`52n-x_7v#z%Qs)X($AOp4|1(0t*uy2yT2`L7`&0zW%SwMql8Sclsms1!9qp(3}Q+j!^N%zAOKEfgkEu(&`YBZ)LO<Gos3-xxgZ&YWNeFg*ktdHJZ?69qvlLBhuu{b}EK&-R&}wfb+V%WZb>VFv`b)3)6aPVH{3tBm0#c{FpU3RNpG!stU>PxVV7se5z{U^ElvtVb97Xx))8<Pra0FXo)AC!P|bynAwC1^XD751w!UM$~WyW4&c)#fykCffe6<@pHoyAD)8!_XtEn{&dTxvbYvI$uKd5rpC79g}Kdo(Ou7;|3UDlwP>{Yw_`Ika_i`kid5K+XY$avCEPv_W3gxbk^=`$BLh3p5Ik({<2}Z^0ngc7d5`z9Q=6PGzWr-Wz@4~SmD@kY)yD{Z8ZhfWu&4pTZJYNVP%aydWU>2XR{ptR#pBpX0qV*gXfwr{W~r>g^%`qRnQ5f`bNzzr8u3xP*P1CP6L%PXmk~(ZM8p<OPG$7>%Byv^(SX61P{T#_0y*_+9r9TC>u{))RYd1Fb|P(l4r1gF)nIFwcZ*PrZ-zg$M~!?P
lgfeornvlGwtwInI?VS@5UXLqfGuY#id!av(8Qbw+IdtMC3YV89?#a9>9CNwU1I?+efs_DvfV}+Olwg{>zoXxO8M=xd%0Hc<zl6?^AEN-=B}Yrhsl4%rwAbyy~bxH3hjz7NH^G9RanhpT0M5pQO4LzN$&iR?acs#0yT7e&1Ey@dz_|20q;hOkXt^o;xbB)W%$nAOr6Z*lG73qM;5iBF!N(}9M4oQ(Ko8;)e{?;3^*QkmX9}!awH{r=(}TDTT^^~m2h*+rph<$$6nL}p0+HiX?Xa%ORz?$g@ity$4^0VF(D^LY&b5rj=>>3=cjN7hq88_ui}H3XO{E<AQ^)m5T_QFOs0Y4PtO`?O1-JZ^Kic$To@?d6FUP~`g^AC0>XU68~*j^n#!#32Q6KXG;cpK61}d(EY#840|v>*_NXbbb`EE?&xWNfFdMxW{$Qv6#V@=h(3^VC`5nWOozTbO?xHivS*tA;CP5|o3G{K^<k#)}wW0Sw-)f0I;9Pnwz#Ch(w}5Dpm-Rytm5+tXIY@>%qdYJl`eQpT#Xcu9ZCqcl>e6jUB7(EoBpq|xm7RU;&_zmqY&XL)BcIvtGz~gX+ZROGD)4>A9&eC+9fbax0P@dfsJFZM273y!0fdlSUfH@2SsnY4YrF=Wf`{@^=h>P3)<|4SS8XO1<S~31iUR`Q*QJ$WO7d&?xecVwY~vk`08&{px~6tyJ*-R;1FA)=5|OS>-gPoybZ&8GPng^E&k@D0$ZF}b<$-~jif=SIR#O8Y*0@Kg&3nL`9GPGbm1fh^k9p`M%R6~g8`wr&dJv(=R9_oNwJ_~S%q!x-rTo4SGCOLITKjEY)af-+YEnlT00Y`xh@GD#9{jBk=h_jBD<EOuy85H{;dVt9&tYP?bX^_?B=m0!Eq*Iud&1&*N+8g?!mzh-@LCxYtMY}cOLfht`+r^j<FElKwNJ;zzWjWqgAyKCM%Cw5!}dCiWr*{wer&R(T<tzNw1oZ&Ch#`EZ2(p|AD1$mv&B$8o|C;P
TZXIJgD>>b0b$i;FZaV(|M{P46$zHre&oBVYx`h$T%TxLvKp8Q>KxrATVj-3?VdAI%svf~osI7PMB%NP5(kx?@h!xGWj@g?smWv;Ox1C)%eyGK!+-?D@SaLY>sVvsE%g#6Zj^a8zt6&)cd>_Q@P_#{tx#@o481UTk`f-!fgud|&PcpOa5`CC1c+^W5cnH2cLoc-^)~w>&TU&jIG*_t)X(@N`SxSa;|<CKHV_;ssPw?L9KU=vo+*jjqM=VQttPTQax{bR@_Q%+RxPkhvnd+T^IGbC7}V(mFSG_cCnY1HR|c=1(TD94vnl`)nVDYHddBMrj-$n5b?b~W5!E==ULUv^TvH#!Mdk)3uhj7Ir#Y5+I6c*7?NDO<t$b~$^zllENXINfLAL1M1KrXS&W$2bO%F&aZBBC}j9-}A7$Z5Txu5<k2kluI9};g?pi?Oe0d$PWRlrLr3Z^L#qxuHfb{{FN-?K~nz+0IOi1Q|(d!HDi1_Isw!2dpspmsH}h!)9~ipS9c1{!C6JwcCGZTa@e{v$ML3SeZ^5)M~}Qh>khT2>Nl;flP}HrJcDTz|F)=&(v4<0Mla87qq7PMH`|CBWOgvVul<NfOjk>u<tSw+y#ySW&rRgh_6QEMo6_7-f+sVxG*cf~`O+r17up77IbJu2z)>osFH$_<5%8>rq>&9I9Kna3{#<9J21)TE6##!>gwy*Gzo^!`G64<LJ8Zbti#0#?FsfM5Yet0SGk8W;~2286z@S8yFpb;+_G8(LE&&3h1wnA(I7{#1s>eZVm25m>Og=v<n*K5e1QZ2U&#i3K!GS?nZ0|ELy~HlM7K2RD4XIp0=MBRjDtN1U^<xsCU?4zb+s^nT<#;eo~hrZ8Y3q3o8FcrmWpjOMl`^Y(}-`MYzaA(n+PlVd8*djmG4lvqbjgAYbp48!4XbuxKz7s4!TXmGJyr!6BTFkpgNdlPEVqlH_k=(_6U@YPxl=dKqXGN5z+81mVD=CFa+HepMm3<>SN4iI_nQXvO0O
kKoCsu|zy#5J3<@bNX&gBi<&o8zv#Dz=|q*w_PIHo5z)_<3o3p@|+>US%J9nkx2c~iKXV_C%!~gGnGeT{hDLW<MlZ>Yt&HWW!VmtbrW_Y?_q97WU#oQlkz?Dio46aDr^Rg9W0@fckoFYt$YI_Fc_pZ@^|<89SxofvED4Ml*4Z(PN})=EyoJ>MF&vk-k@7xD<a27Xbh7^%1bq^L~(8u<A!OT-g<|OBH$(40wVx~5%EDh=Jq_uMj$s<a5gTP?NUAeF=Q86CD}U~MGBaNA=`(6JSrbN93RcB(m(Xl*TtfldY;+K0Y*DvVObT9$E)-c%as5~B8|@v)^{#TB;yBBJkW9G&+7eDaZjdi#Ct}0*85XQ2qsVD153zA&7yVqOVy|e=61Vhd%VCi2x_u)=KU3bPg)TS1r@l!8f%|X!W*O5+&BFn-ENL1X#_?kP_*V2`10i5SSthM*JGeF;sX#ugSL&ax`dUNt|C2ZBd#eJx%jbjM&v|&jreSSvxQz(9qK;*E1~!8Xkm#-zX~$qt&DgLXR-8X6}66~IDZX!m=irtlqse(trXZMLd{^oiRv>~Sm5blt$g)lj3$=>YNb@zRM$W|YG#%pmr67$K8@@Qjh2S?0meMi1D!CM14g@eLtB;sZC~$E#g6XYCCkfO{e+nhwKf<`Rr4dm4jmh<TnRNlffS0NKPoj;Kt3qpjg6(SG#-7Jv>a1_6^}d-jkWx(A8IbgEwXQ+f1fsY{9Xn-G9Rm{S=svvCjK2$I)}bgqPT&bXRdIa@Q;<pq+r{SHY3d|_Iuqiddwer4e>XG>@EIBVV@`)dx^=})^MVJ2&4T&*-<D;=IMC4D~2X~x<cuvHbM8(9H_36f;0yib!ESK|N9~Xpr`opR9Cka2gZyAjJd7@XO?rIo*4M2lIOY<B+jmD&J6;;TqlSnyFrTRPCd<M0nYaX>}jSbCB-Oj7|y+qaJTW}s=gj>^56cPf5~R43KoQ=*QlCAFSJRKbZ0`q4?5D44L;QOG{k6!3U)U^
J)WxQ#OLrQ2Fsg5m0zAgQ}rzf&Ny4m!e3dXQ9CJYjq=89Irk9DTUtyobkNFJvGgS316?|+g2)GB(0y}ae<bgUKndNQwic)akZ>Y_oOm1XjRw?0^CvB@<;badz7l>qw<S{TS-`9saM75L0@7B+oQMa%EQ#DJ*-X)$!jt7QMwAu`m#|_Dwf){fSC(Adzk{g0nJ~FiQ4E%?^)Rz2#H+(l*CbeMJS{+#?qMlAsY4a|#v1HWMVULA$@gHID51C1wq_mJT4yXoXAk%;<B`O(1A-V##%pZ^HUjtPgIeCc&iCoT2dIUSQ54YFSW}q~kr$tE=6o8@@MS$iTwke`2jh=oul$_too(@q+71uRxtw;2&p3=3u9n7CQNyY=CqzPxXjxRZ&_V3z>RlJmI)da@&K56*^ljhQ^a_Mk@(h9U`|R6<s<_Z-A(X%wbH=gk?{5>GjeicB?41=U7_^f|80l{mdLgY`k%?TUcmZj!EAVfHYu+N{hmIZSYIcbmbWc_IPytm9_#>ATY+4B%CJzBki}15i^p~ZD<_iuuj--@HN)S3+;<#Z4R-!Z!f;YR2I4>_+Uy(}OJCX;M430m4#KnK_XaFlbso8Lvp&hV6Z8>ypf@jIb0boV}u)2`lU(0J(Y)0k*!t*xyL6<iz&{{Np2WJ`UqwIirL?hr$$}g${NTQ~Z&lua5o4q3RdXtN{3SsQK`FGoB-)*Iu-FTRoX=zgTh`2X8l2txAw3L&plYt%>c&>e{Al7CYOQg&AtAx`tR5rv!H3H)-ZQiR{?Qvvi>(AuYH{SdIP7@vf&=(>*zOva=vUX0d4V!RMi-SEaOUFvA0JJr^7aQ&~t~WmntH-&Na^i-Ybl+k(DZ>H+CAM}WpIEKX9gqas`Ey9w|0x<IJ6(178L>hSdnUxtqaUi?71+#ymkt7DUDQ|kJD9zv?=><55IHi#;$^6bxYV_D8tjjc;t<u`@tS0us6)+q1nB%a66F;0J(sp`ELR&ev<NqxH_9G~$+&Oq%d>gtt<qSv
vqJytAf_pSLI~lbmQnt!7paxB%5H%vvWcJmu*t$<vm1PP)+SKVa=qJB?jcyGt0lycSWU6)K{$C!*-QtFS|@=#0Q$djd?8Ns5@h?+S^oA}YLgsogr!rs%Lp`!*nv|Eq=nOYl+D`}=9m}M3w4UqH$+8KmCk!5<P}yd9u(_4^2D%y=6#dHK?|uLH{RL)r)bC&r?$wRSiiItEvH_ZC6!MozxKQ({2T$}1+P$#FrMIQ1^BB#y4TI^%%#S!s84EMzzFvyo@x*Q<`xwu6dup3|53GD__sql2qP3S>-L2tO`IO5K4=(-L3nm_%qlG2+h|2lcydb#<i7&V(Y=-t$TviPi#Pls5g*SzKY=s~@&C{UG~@`Bf~@k@hrrmAs<{ac^oPg4Z;WgndrZJMW;f4TdBOd_ajEzp$#OvFL&du|oH-pXTNp@%=s*otc;lO3MOXUHcO8_84c~J6=Y=PbbS|({o>dXPDob^AapgQo2nU!zLnS4nUyyr0K7zC^(=~7}8f8M~Q`MvZ@n^ol(X~<vT%kcckcaKOWwcYmAV2;<Rx<t=i$mer_S;YthcV1VZKQKzA9pWi1+|0x)JQ69&|w31HD(~#495o2+*rRxKGm(F{FburSe;f>D;`XY>biQFSWP6_TH)^q?DAw;<~8#0aU&LO=dHe$2+_4?(63{T;5_i(Ll-?}2GB_7`+VRvBv1pFH}*!E4LmrR<Y5_X`!vaRMA$B=n|U$=0oE3a8x`pnJ2EP4%m`XPbPq)ue9x3fA8a{Wv=K7)C3ht}!0!Z$wr{(Z`kl}a(Ay){ocL460+Yr&syHV*hs}<Jh7tvmPkO2fWz09>1_&0fjQ<xV`Gw-w@J#{#W~+B~L*w^oRw7g>Ly2+7f|RGZqj+RwQfddp>S4KhP(ebG?k!i^^J1-@b%sO5wTBMtq%kiz(+B=xYjeTN^b4JiI{&b{_{k3<dxpPkPN*t7zw&_l-En)b=f}HD+_OxoecexcS7W<9B&YWoXy#p9UG<_`;cq0rbOhjl
?u-E%Y>VQ!)mYRn{V&<b{(m)uo63<ZM$eW$d|{hjF;GZ~vQNmXKvtC7`r>#)J?CtQ?|p`xMZ`3Lsw?%5{3L0gmugE?pcqRdv8W4rM+{YnzmRIe7HMWzxG2)Bj~F3EdE%gu{<-ita*x&?VQNg87CY?O7~yZK#G!oS<aJ`kQ$C|Bviu%F&P?+9qPz6H9JykOS*khQVghTV-|D5zdSBv9sUBhm(K|)wls<0iP`7H`vtg)Q>c)Bp@v*Y?jxTxQ#tL5}PDgWa)L@pT=U;S=uTF$JavCtp5HH1TtMGeodSK0g)K(ZW0M{3^X!>ZR4*;jtQfz%K>@Se~<YhZWBZYo!ZATd0DQ!(%2_1B~XL7!xz^g=mLEK0+mQ0+59CXk?{xqveyN`o;x+)}AL{Isf&=L%#2AIa~7uIf5E@F;3TsqGY*i>s0F6rj-J2)7q@vdh-e3oS|Q+kIoUzUzexsHCTi3*-m==eG_8;93qNgCr=O?j&wO&l}S><^9Ih$|8LZ`1yQ(#nEjs_3fQXsCdO*c1oU1X{PnfNGx7F4JORkG7jpUfmKr$=v$7bmCn+ozCicNYf^y$*?QJeha^((jLMwm7w{Ur})wUK}4bTf!)-dociS57l5e0;HVa4P#3JGbU_}I1jONn5-_loZr7cE6?e>qY*5(czWgAo(GrMP!tzS70OH%sFw>MqoQHB7%IQW8%R%j{EV^R9%Cj_^K(doat8dXo6!&rkpGM-Dk=$E925sq6n<9#+8@tit@27;a2(ipBzvtX6UwWg<k`4(Eh|y_z0kyo)*liEYw3WY<odaHW$h*y%I2`Y}`|0>OJ%1iICt)Fm+`QYjDj}xCN6~pK%#q`mi0iwxuZsj!)31U8?J8&FpNP1qjSM2-PpJpSS}SbjQEoQvt30q+=jm%ZV8q|Xj;hGf1ho(lI@Am4^t66h6amqGWkVJw=IgL3$d@j@W3BQlM1;_AxZ}$=1XxG`!W4VfQ}@$O_~^lkfX4=Mgid&n85t!=)CIKfTf2p;
jB=&<5B+aJdAd}pQz-2TYqO<J$98*B{D=ZLQed!z2{t1Cw0_;PZDfW=pHL8Hw|F7u(ZVQvC%Aw4tvxBO2;Fk7u!pY1w?1m<%*PN1<$J5yt9XNTlu<qhVKR+Mo0c{<RO4^o740%bZ?Z@9@l!t4rG+@THHq~owT#KWX8|rJT;|t~+Af2Rq&c0vkKGiHTl6AU64!RRC7yAe&%OGe<f+n@$JqvC2cm^89=l)3^QVt7m+=iaS9V_+GqDe^qM9NX_g><6^OXS4e*U<CdEoYq{N_z|k(daYU)-T$7z;#IeekMBGBh;ryzXc%9^v=BRdwn^&{DKQ@{CO_L>GIonzvbdHd9ep%q!-r97b9k0Y+~{(r_$;F~t{96@{j0vw<^4h+kY9^u-^Uq39E)?{~4H_eTj&ySL_XFtc4EI8)GAJ(?s{NqFGS#>vYZd4e0Bf{9w6I8q{Lb1X8VLXCRifbQXb4G(CfUMU9YNvKtLAqM<Z(}}~&dm9+i(o3r7)BD3)Gtd9IIe+X$LGXNJXxKFwL|;2ffFH}-QuG>9!B8i+RDrF%_8Ud4zg<9^XfcA^w0&pMGs}%3(meY|5ZEly!B<RAHZH+OSu_aTD_Ize3iqc3#<|5-(CwaEfn4HVI*i<<?uip>v66C>X0B2HlX!AeMJxn6QeBx-(YM&)@bc4e8qA)L9$?g6!J*a;BwDGe&i31`=<K`ztMIM}hpLO~{E17tT3m219(Snyc)oo${xi==qz&?#VT4MZ{=k~5KU(jUxU&0Q0<=jI_gi)dDRQXQ@WLJ-m*w9rwbyb<OW}f1CEEJ}weLrqc=uBz-NNqnS>3o?Vv;4N;X>{r13p{_z*$V4&L80l>f!L9a9t^t3JmLs*7ys65#S(1VR@b#aVWgy*YwxMLD)*>aAZ9S6Cat>xsN}kaL5a>i<)ApdtSzH0TX!LyDtU>cJ(QcxVWMTPM-ZAYlV}!F~4-dmJtj8f8wNH9GIw?GV%-`go4{0I>%P3S#sepd}KwH6yPH^1iDrO
CJ0t$Zyd5Y<2bApSBc)iPCeod0~_)c_Cqet|8Mjms(7W;-2<U!P_HVz(nf;Tv%Zst3P3Lm1}%GH2~Lo6%Y=stBpA^uE5z#oGn}*<RHmv%aU7Ey9^f+7lKAcqFI=}Y%y6ICGyp;#SKb{@Xf>k;af>D^*T=MX$C?bQ&oP@W;XQ^!?_qs*<a`XWSmjnTiO8hZAAO<19lSb1diyybx8(x+gDVzZF6L!k29afKT`hqKQ}j8LtN+irkcaUwpiU&@tkvJ~Mc)#9^Y-T)iKo-+?YQgSo5a-er6nr;(eu)(ewFKf<u}lS?q~<tF&Ibu*}CT-6CS@Os9e8lU2tDPI*$doN9UBkb+J#S<EMv7RYrgZ|EC3eMlL>1(*BXX2N_6_JO0;;Toqd8V?3K5@Df5Q>@>g5QuYHsSf?Z{0*f)Ij9qQDb!qg%^`r@wyGCa<d6-C4gKj(Sc&;+Fmk4PiJx6Avt#z4<La6WxKrqK<1B&f5F7W~tTQ^5<Ji;E~&Hs`uh$qmpuHgnwow&(zR_!zL7`Q0#Eh?POY^ZhTU?Yljo=0qGrh($wBk6~0qCoARx}I6>%P7K|((-%kJrhb4HoQAJqKf(nH%YNdzH~~=$}09p7bI7<D6aTKFf^rnVq1>C$*qJ<5}8PGaTJ<<`N!&-PpKMlX-c~krDiHA;DIuS{mSX`c{3t_bDqMGOUDcT39W*B@(DVskE;x9I{}^)h7Wc^Ss`m0{A;(X2jAXPRx$>lC>y*=mL1RGmnBn+8_)iCAaoGUGOZVMk>ZS8>99~IBZtSr19_C6IAOhk*iESSKE&axMW2Ph_MUV}_#(%JkG{#AA+_zfoYSZ6QN^zCDjFcIZ{Se{Unkn9h<>*$&Y1P}x{cm;I(@23ApH4z#f&_fYPF0$$?{B@!!k*D>yZP84yMq0B9I^C)7s}AKqDdONPUf&z3)T`n0CuwK1-Sw2$Fl>Ehp;y>4Nv7swH?7)`Qq9u5zfb0?>#WxmM8d3)9h`Od{WJG-!;fG_u5`OBBF#
2bFPFn(09c-iX*b#~xXass`TV1tjFBGEAGSO%98HP}OH2%QFP_7uB)=aoM~F<pSs`W`VPmX&i>2@^V(+`|ZrKSu;~7dN6G!;kukyS(jMhxaK=x3C?Xu67uDl_tTsO((7?U%7jqxdB5<hu%fJ+ZxePdul9<fUBO=@_6)oO^Xd4hg5|4*Wp#Xw#LS^8KDRy%ZKZERuG25>`U{X!35IhERG-?A!wU{GeW#XA-jWt9R$l!>se<9dlTp1LJ2Ct<UJlbwc`S&0gy#1?dv0hmf20uns<BUzqbUQBAZNajt{#W-$mng0W$QJn@{)SZfbje*yc^1yU|^(@eOXVyfrD<S5Lsv-?7f!T3EM<<zj#vY+A|?^_7eg0wdP1&pH8DOj8~(swDDxSI%>aQjM83{?mS-cvaEoCb{L^@WtfS{UoaMFQ5FcoPJ$z~eNP76n0iUAjnn`t`guP(zHSwGEGZ7z0!hWh_?$DE#Lt=y@<}1OYuTD2nUTj(sYlKzCPZEKZ#eL6`}C;8u9N)cC|^9WNHp}Xl#;@577hgS|Gy>VNH5I2(;bKWb@vykXCakLPsK-g-K5xB`R+$`7#J!T@s}OoI^4?wG^89YlSk2no`;S+p>q=5l>3Wgg*kDnMvc=xs9deAJd^tS4bQD`@c%)d%3QGkJKzL$Jl<#eB11<WK$|3^576GYgvZO?;Uroh2sR!F8XPSa*d+tS8KJt_-9*>OBv=X(4O~r9l{i^P05>t7ovYJV??hT`Z~EF^<U303YNZWGpYS@uMhY7G@k(jY7YB+v%{`<{jBNZYBIvLT-SePpg_ZK27dm!!K=!kq$xIytUhR)+kGf&k7gK<S*mR!C+QP;nwRp{*EuDI7Y!nyFh#ykWxzCk9ePe5!4Lu{a^5{k_9U=G{F307a|MUuEb2;KTn6(^>>F_xTkC%s?CV6@i4Z2YJ*fsFEu`v|!Bz_K~k@TU}Un=i=OJc^_lu1|k;%n&Vl3rO~5|Wz(^}MRn)>7_&2DQ}_MuHR~G^?t-
GdO3qM~z16(!t75k9biAB>X5n@o(Av5wkS};sUAAwN72ehR_lfbx!<BQd))BIQ;=?C$Jw*obsHW^w3WFX2tcQe<G)=b`p$Qw>pfP5N{_#=wj33vQmBPbJN7XpD3{bQX(%3I)BZ?x^S<!89#S*E;TIR6&YJZq+atTpS~&!^fb0@^3OHn#XXp_Pkbg0W#m3DB~^(l=^o#$_#fvHpdgwb=W$myw#1K`xa6a~RNxwmjV<T%UpgoOIf>sQz;&y(pEq3$e{HXZt6-A*?cUzK=>c4~32?A_$pIox@M;UN`WksS!eZT;@q}Uw+A8U~yhz2ve9=*NLP1ELieH7v_K?8jOrP?XrZF~KFQZ@(%nThWo#HmvMgXj#-<j4?=5-%VRQ-q^qg5ZQ`N-X&4X7rch&)Sw?M=qrGgmXEIOYG_4-S}AqVgpQ6BnZh(|Ty53Sa<+wxR~NK!44%BjOF;4pA_miqF^?m`MzfC5C_qKCs*QAs@aTIZTE_EO0e;E!&yHewo+NR#UH(%FR-J2%(>n!B$QHeClVWmry2P{evJ=3e)bfUjk8>$|)+b`j(zR@FyNcVP81^WJXwC6D3X_lk+?g!x53JBtBUbHkiZy_~FStT9*Ml%^-fWpM)JyfBu=lQ4wIu<c$^_JUzl-&WN8Z@Z3#C949HN9Xj<^jwr~DuAjBSt=!<&+KU-TYZ?kMG*A{k{5)M_{fb@w=B%^8aorr7ffHUn)@?G~qYHnocQk1nPI|4axx_{keg#xT>Tvjyb9_6`lrbZplI1U;Sz7db%!+#2sb5>vD2=9mUy<@evi}`!S}?;+qtBBD@|BG5fD;AbGDvY<YGSH$xq#g`DFoBzfhKT>urG@4wWa!oc(c7vh~!1F-RQ@GT=auU^hCl(b<6v1*eYlKO@z3;mo~c^b6Z;c5aj*o8PMJNag*2_h~v*}{ty>7d->~9w<6CPoY3Z*fR#<2qHr+d=MRl$WcPZS5pc$?2`GWO=VR+TtY1oc4zWARh}YvyU1=)oV>y$L
k_kGpD_N4&_%0dlAqMqzqEwXLeBF``-sxWxj3gWmEZ)|8R!(M?QMcQqUwXG!8_RrtgHQvNvY4@FBbmUg2qPd!hugyY2P{nG<l<z{VP0I>4LTYa?Hs3*-AS`H%*^4IN<DhJg2N-AmBb&fvLw4xaJAJ(U~@;5BJDF!#NiK`=UC|+^;^8vVZo`4Ze&6DdoLu<rz_Wj+TX5z5LtYkDZLQVRE&aw6~S{rz_}(q-kPu?Wmv!4Ux?7}#X6q4UEt0H<|tO!Y%o+#WWzw2Q|h&ris}x!$D5p)9DxO|0-oVI+md!Vik+CNds(+JAj6yV@`sv|dm|ZHH1@W)Okm`2{@49$D3~>Wp$5Cy>?-!$u`M#D6*{+5;n#ms<H<N~y75=^fPQ3qVdv<FQ0kF-wj!P%k>;?;BXSWaFDFab2Uh2kS8McDV7X1Lof9}kiJm{vgo)*e#(2~Y-|=1N6n!fP#A(r!tO?Xl;p5$vNI;w6hwW(Bc5n7-qQEH};CgSn+EX^tw}bwxA!l&4&p}5|27#G^K4raE1R0eksv$w^bX!Y;@A0p|Kq*e-ycU}sF&-2d7y(zA*pUG~c7Zj~I%Bqa-F99$qo?km(1i0naLvFDn%FAEn!q2nK0L=_)5X&q1fk@>F|4QQ<OHRZ3PX}{i9OsUI9d0)E88^m<wqfOK8=2OPtE?=EYZ4*U?sW75?8w_y)BFqSdRq1bF30Zfe~^2l*IaEhb7n13{bawb62MKl8xCpzbsrev{nQQp8N$<)}nYbU+jYxcYxz*eIN9e&VjQukv!fqSV!f|6*#fte)7gj4l(qk>FLdRb<^jphSYxvj!GK<?7OJRh}IfBFD_K`8ZV@k0$bRaWY$rtxbN#|{%{t(sR29WXAxR-vcgRYB6i-)DDt*8vhTgF^AA5cx!Q#PK?Oi+X+jyf<Kdcji`P7EQ5Fn;!1@VW?Fp7s+#l<`6NSERcLsBEYb{E8EkJgF(Wno!F`!MzudzE)@-cL}7k;l8E&z#*lK%NTAD5cXXEYCS
k4n7~!l#g`nfeJ6X*Q@wT}3x=+-ovXQ!hXK@H1_^9G5{x0bG$M@)8H+Jcjmx(WIm(OB984;hPL+3JQr65XnacCB8z+H=58Xe3uiiA9&0+B*mm=2OpIM#V7hF>sT6DL9a}bAz8VRL30t@(sPV7Am%g%-&vP>g<yg`dAX3k>LvYgnj$(wg^AeGg1qe`F&rUpU43_@A&^`P${}RPt2F{mm152M>#fGf+g!eQiQ}*9PcGz@Yn7QnFlm6_7`Kn0?JSJhTYEi&j;Vm-?-q`+t}kVQYM_j?sYS!zxL==Wbb6E`Co1ZoOgVW|Khb^K$YAK}vMi$6XG%QY<|<zb4$((VY$Y+3djX%du%)sh53h!-RaSrUAcjbz8>=|&C<zA=8zT2oY%G=vGNDSWZ@)BXTe=v->i-H0o)fUxusB|(C?=<oRT#yO3%`j07pYpz*$_0rCo*IO#&rvTqV=1Wgumy?CtEpS;n)GOUJ0d0((Hv|)CqU9+ZF|Hpb>B#AyF<e;mJiZKIUaEPOkS1KsI4rnPpIKJU>HXh_GdT3Aghqc!lOAs>gq8vm718Y(Z-zC|0Wz&!V>vV0KerVNQ`cHFp<MWfl^hAA=N+qwk?~=xKW~zBxOjFdAoLqDQ&PS91IL-Iz0b{eYq4;Q46JHmUK~?Ja4adsfOcO;+D6eq<5MHrWNcO5;7>d|R|7Eg5mm8}Dzj^>pjScis!wizBdL{w82BkEtLl+FGFv%cj%%CF!!D*jv-fDpda&^eYA)sYNRX>)D^dKJ#uGoi;r1PsoTH!PC;C>_@<PA1ZoHK$#`M1y+5qGZJw+HF!R5oQj2v*>CTfs+a#Dw@zI3RX1u$Q}Z8MNFsKVT`)|mx*#MG(D80jwcd?KB%p`Gq0NJ%^JN{j5t?ZIUuHXDikAiONhB%0d5MF<kF1l*n=&y$%nMC>_PzM6ayjK9e%0Wc*{x7Iz&*0HxzUaSv+b8m9;Pn&h>oyTXBRYmQCPV21b5-|0K>T)NlAgf2HOT}@DJYFw$zKL
J$kdkol#11#E_NT^_-j2pIyiubaRT%W~%IX+LRZDHy`TzUb@-Ih&?8CW5Tl8e+g?{Q|HMG0XIV4>86a|8f4uQxmv+C!bcw)@ejkp28O@`Sb;>5&LVO>8@CSBMtixZvA(>X=lh+LOR;+SccVTlgw!9usN-xG2`>MJzmC9cJ&vME^nWKS9;TP5&^pNazu4Dgni@wFRnv%<m#OI~zC9r$%+_9Zousu#VrNU#0$f?D)~s7o&e+anVKeji%57xtc6@^C-%w}_;kSlGeK{;VHQ~cug-f<b(^7^6LPnrH{Dhw4$HUwUD`DD(`q|>00pYg@;YhW{^S3YknZK1`XWRZY?;L_Ht%n7WN#O++OH)aUlj*O(mCA~mZU92RTfSi}l_>-8Z672o41Lq)UeaCu)b)%oTW5Omw<sCv=Eo@Y&JlJo;fSn|1hfQ8dELaEyi6&!041_4vpVJ%Y03B&+ybgHqumt$Un3!8kch}?Z{V4a%|EwJg59_TeaQUcP%JI~WG{>uU>z(TU1~vbZ*@890I{xx(k*=G(<tx19idNP$?J8sAkjC3tLpYfud|gqIexgnH~P6d@QATRmRY<ev-}T6g$#A1<}vMxGHH61drcKuTZPA~WYYp$&x!k7Lg@bHAlI3e9VXUCKJud@T}(j`4!^KIlJ7Fh=Zmf2+gOu9Hko}Jvt^CxTILyT*Kov?(Jb$h)v@20(#LJxZ!pH}2-~%Dn5fF#NOD*}iFL%Pq(`r3$H+6%n=7?@oQ@WASDN5dvzq)EBP6L2!Q;YzR<n}QIYBFw3Ks-Fl)h_(e6DBromr940WrDNM6Ebx$_+7>qf=N7oy?HsP8^ACD^hm#rO>cVB|-ZDS$qlwqA3?R_%F+nQ}&}={|jQ8CN=v!1EgT^3-hfcC!S{xPf4ml8+Y>r5`>Qf5cFBz5+^#}fUDgCAnwN+2dw|Mje~i)laA~$zS^Y`sJVDfg<8IWZDtN%=*{9N%ivMw9G75ZWd9;a7IGR>A1-Zlk_>VYmZr?-2{TS3
UXKbEjK@3%<5>mi{9g8Pc7%Zp+JuOdTV(<sP~CTjUrw}0*LrrS_ul~REAK2qz`GjQHS7j+GULqxu*&TTR*;j(`zYM;cYJe%S>A0`v(QDgQrk%TfKUtA+G?gvm$izc8cx$o95>--ZM;AmWy?>zwZeze#Ll~MdB-Kk^nR%I#%tJ`zH4Ca4VHdrTo)nC_ZNac&Jr8sh4_E9;Ln$GJ>`LuGNfI*YCdcCtKP1^f<@Su$`(g`ulM!XqEFyh!OZFft~Yz^U{tiJa*h9V$(g3tOhe~)y+`7aui!me$ZG1g<G#cw{Ll2fokGN#g!@t8SJjfu^XjEXy?Ka{IIN2U6K*LbdZe4ctN(U?ol;2P2ePNHpOZf5rndsW@tSE*DOP%s^7uqfZ5EZC05%<eJt7wuyX45g0Fm;l-9mjHRnz{nU`MOx+;=(>1wX`|fOr66AgtQ}p;x^sMBn8%J<e=e_tStCx41VR%o+;aD}IE8Ed`CfslkV)=TgsiiVcOk%+E#jooy-_8JLBIDe~AJZfjFXP|SJu&?!Jsh`4U4z?k8ZFwJ>)d{}@`oP-!km*W@9--z)6YsZEP;3}CDm7-4)I8SH5f;lxU&@1i0tZ~OSQFV2XqhF)vlyk(fOb=c}u8<)U_Rgz!H$GliMR#pwjA|rIt}!ttU0_h$#{!>Fsrcc(WpCw9MgYy)OC)JW?A6X6{tpEl_GM4ItJjo6VQ{?mc&eh)BS2-Gua#bBuZOMq1_<ej)U;T!>>bEm3Ut-6)A&9?1icWld=T|>dzU`7&ygUQ5WSSa@*O%&YU6jUS}fFp4d;fcy<)EnXH1R>{tDJ^iHfonp4@0O32e(<3nnMC?DOVn>bP?u4u$0}0ePQLcbXm4IQX;Loo9d?ur()}ipCL6twgcS7)%0+W<^$;+$z}m6<o5clr2g-a#|i87?ZSHM6TXU;>*e))i7M1DsX%i(P)3o+0%7kTq7U@xI*I=+3uxvCMI4Vq}SGIylQ6eT?o8Ze@H-hrOidp*V&uyn?~_4
$RP(uCiMCfc@sQrSNX6E;-4e!be9H>wh1MHJbnp3Nt(1zU@(_Go5HC?O1|(C6d(RZTKLa6jkjs4#gu_Id%}ecpvdk|+BVrIz+O{Y&nS6l>ZAQOEpHcTSK=m#yg#(A#^UBEPR2KOap!IYiJm<2Lc}ap%SexKTUtI$D}z5L@tWHq@*8O4MEQc5nKZ-k>!!X<n=CEKx>{Zr<n<6DF{k65Y!ITxY&_yc(vx^V3}kQvtWrPf<yM-<4x^dnH`p8V?R--&M+=V2=*DFI1YY{uZH2j|$<jt9u_9^jxEExbb1<83%*j^9+=JIq-MR6a_!#mvO=7LyhM_2pgx*C+H)K=0D&w@}1SiBH048Uj-O&kV=yFq2HsFBPC@$jQj=S?QurQ_WNhuWin(f4~veTBs<+p-xP>a%*-~xli4|mCvMvR%-!tg>NS)225+$9pYmEM#&)gtd_>0a?4Y*vH7EIU<KQ$(TtPu#4S9a@3joBXjt@Cta0q2^OMmL^aWMk4(8?IDjQdXM@9reK_PVsfr{m|!L2E-`f=_BSII*0S@nr~`~8o8a78agAd;ix;uYM8qO)X)^LUH53O`t{I!I&;LJHsM{P3ZdzPFR^-9;01iWC9F73xGA`|2uYm!{ETd2NzKkd)eL)VR=Fng8i}sdw53xf)dK0@~2HplWj*QhwgSz}=X)Or1-&%{A94&OYkcjP@Npn@<_J8Y?^)|htKh3nx&Rf6jl%s&)a2BWfM{KGAOyzLcdUu;@?c0RH4PqQRYd*RwgRAy~_3YQs9{G}|kKaB<WeJrF@h9PHtu0+C9foaaa;OELOM8*KUrHT7Gs$$`Tthf{sFm<YL0qvPBjW25L1kj`ZxAcqfi9X*_kF7*rE>HGj;f^l3cUsf!Ry(nXraR)uRHsy<mcNh6|uRYKa2X+`~2C7H%!u@2UhhzyEVmU2m#FkTJ=f*BRPj>e4TR-&r}m{Cludid7!><<~NuNoDjqYckE01b%o5ul*;q2$hNx_uf%lpk;bMbL6Y9H
onYu$xGQ9*rYi<xQ*htPfU|~s<wFH>bO|j_3KKe=xC;W}OVo`-xeV2a+t0NO#!|XVeJ-#pVD=5wcIB&2JTfGxdd|ipTpH3U{7$j{yX&LSPPHjCkM>(^ZcdkB1%WNmb>-k{I*j3M$)_RjtlZ_w9E#%t3gl=iwFO3go;6f!s7}+*phR8(*AT@g4%Ymies?_25mRAo2uq^k#DpwE_JuwJfV{8waRt97Bm&vYFLY(mv6{x1J%jVWWNn45wm)PDz+GfO%VY-&tXu7P3VFxOb?RG(xIIZUc9|P+!ZyXUTj?COiff}y5|DOioE?$4nbTbTa6MP`kwyO0!jH9IFw}`_r<d~!TCURCb2=drybC%$W&H3CT-JsxruH<gj5gBGl{tCW)PknZ+094AR7=&VHE@cRjj-vPJ$Axj{@FDv?b1B&0%AkL^H&BvPGRDPs*y7?oV+kY_P|yzBgg{h*bJBK^8#43!*0nGsn#CM^z~Po={+topQo++aAi!tCoMdQ-wR`D?*z72uvhWnby;KcGULor)s<D;a{a|q5hIaxt*g%W`%%9S6Apf)8fd|E7m{@s9dZ6psPYkPY5*?Lne;F%&WEwv$a><NObi=feqb~@$!7A*V3IB#`X1z=mS@@x&jdGYPXvVm2gx2+dYZc)i1(3x*pRc-w<{b5NF}wL%G?uP&p$eJ(N-;@K=_`6KqaTV5}37XD07)c`HqW?wGjF&ij9W4O4cpc$^0-a8rJIR3+8T^+~g`P{H(FA+`dXZGGD0SjQRP^Z&xj-5J44g$l>S$$=Mua$wNtgV8vM75=wAu$Poa&qjL0k6Yd3<uthnbAUk)~RR^NfWFgOO?low7?!e$R0V~a@4|#4x^*HBRWy;SI2WOs&*5Iglq3Nlk+xMMm4*9xDZ?y4kXeYT4k$@{f6?q0_TIWXPzNd*7zI|h(U`}lY+Zr^81hRbZ=zAnFDedDmSit<$HA3Em-0698nHOs3lXwy*54fdPd>%Z--0*;6hb>fY)028amkrKq
kfi(q#hUh&BTWq`(lDAB{OG#ls4W@nMJDf=4z)En<U+U(hRc$&cUlBRkDXExT?2<GzRC&rAhjsT#kx$CP^u?gcbPG-iHWGwep4iYJ)Z4{sOQjH>PMB2^vFk45%}A9GEF}^bj-!8#;FfLGB?jlG7gOQLpl*Htf5XPU@xSj#PUyJ^@+!vgkN43T}@lGdA~t!hyL_)J4zx8fp7d3?7tns>#ovmtt<prN3|5xV=b<NM{}P8>+7^ikFYtPMQr}f6-LJcqUWj4r~c1N`9%I*{pY$l9%Zv)K6%%cLEx4QvgFJ4qmQonp*%h0h7kus7SsH>O#mn+4aI4W73B<PAtTjv25oYGxBQ*Wo1di$tdP~hPfZP9`T%k84DHfGq@gE`SP?9Q)lK#91lc+J2^JM7;LCE@_b)1>0=BAQ@WIj7-8c#S1nI3p_3a_xe=G%MQ)M1$HonE16f2ZscbQ_H^B7(vEa_$vu;fS75I?&8OXg<8MaRe*^nq}1cIiR7XTg9d5<22luJE1%w~%e;(OE)vh)r8ku%eg)Nl*njGsBh%I};o`y3@HBNlpJean@qUi)VaPb9`2JE{xk!mi$$-p{IbC9{y<SBrbQ~KyG}GBJ><|0gf(adbX<~$1jnKi&$HdkNgZDIdN_LKyT1Gc)yvx5*o?Jov}L!me<6l=!o-SG~k`jjXvO_uNuZ1#`cJR6*~$PWj*ZWw@YHEWbD9BRINKG3@9WY&Y2JCvt`IH1JQPf+Gmu<xu5owI6)yq10C<?srg1;Jq)7NAZdk;s;>XdAV>B28(D`hR()i8f*3@jO)#EJ`uP(Gc@8t&H>D`=C;K?(%{B0H+&y5pw{IS~Mn?Al_#nnU-#hUaFIiW4@s?R}WSf8K$wWFQahuS$3m1<|zO1-~h;MedCKq992*9%rqa6M%EbwH<!^XINGfy7dYyV1ICD7#Lhok~*?SK;go0$WBWl$GgMHNW?tMhUh7ayRRZN+ZSE5%L;qGoC)^Cs5!X&xEwz1OO?)=qPm;-3FF
6#5L>AC#^gSxm)w+S{-{lF6jius|u!?*A^12NHfiK<D@YI0bY?N^3g~85Z&Q=1E<9;nqa3m8$Fqb8G+r
"""

def req(ok, msg):
  if not ok:
    raise ArithmeticError(msg)
def log(msg):
  sys.stderr.write(msg + '\n')
  sys.stderr.flush()
def dec_blob(b85_s, mode=0):
  raw = base64.b85decode(b85_s.replace('\n', '').encode('ascii'))
  if mode == 1:
    return lzma.decompress(raw, format=lzma.FORMAT_RAW, filters=[{'id': lzma.FILTER_LZMA1, 'preset': 9, 'lc': 0, 'lp': 0, 'pb': 0}])
  if mode == 2:
    return lzma.decompress(raw, format=lzma.FORMAT_RAW, filters=[{'id': lzma.FILTER_LZMA2, 'preset': 9, 'lc': 0, 'lp': 0, 'pb': 0}])
  if mode == 3:
    return lzma.decompress(raw, format=lzma.FORMAT_RAW, filters=[{'id': lzma.FILTER_LZMA2, 'preset': 9, 'lc': 1, 'lp': 0, 'pb': 0}])
  return lzma.decompress(raw)
def dec_uvarints(raw):
  out = []; v = 0; sh = 0
  for b in raw:
    v |= (b & 127) << sh; sh += 7
    if b < 128:
      out.append(v); v = 0; sh = 0
  req(sh == 0, 'uvarint truncation')
  return out
def dec_varints(raw):
  out = []; v = 0; sh = 0
  for b in raw:
    v |= (b & 127) << sh; sh += 7
    if b < 128:
      out.append((v >> 1) ^ -(v & 1)); v = 0; sh = 0
  req(sh == 0, 'varint truncation')
  return out
def loss(q):
  return (1 - q**-3)**2
def f_pair(q):
  return 12 * (q**-4 - q**-7)
def g_pair(q):
  return 24 * (7 * q**-8 - 4 * q**-5)
# ---------------- Stage 1: Exact 395-digit 4-scale local certificate ----------------
def bareiss_pos_24(M, scale_grid=10**10):
  req(len(M) == 24 and M == [list(r) for r in zip(*M)], 'sym 24')
  H = [[(M[i][j] * scale_grid) // 1 - (24 if i == j else 0) for j in range(24)] for i in range(24)]
  prev = 1
  for k in range(24):
    piv = H[k][k]
    req(piv > 0, f'nonpositive pivot {k+1}')
    for i in range(k + 1, 24):
      hik = H[i][k]
      for j in range(k + 1, 24):
        x, r = divmod(piv * H[i][j] - hik * H[k][j], prev)
        req(r == 0, 'bareiss exact 24')
        H[i][j] = x
    prev = piv
def exact_secants(q, Ro, w_grid=10**10):
  u = 2 * Ro * Ro
  t = 4 * q * u
  width = F(1 + isqrt(t.numerator * w_grid * w_grid // t.denominator), w_grid)
  req(width * width > t and q > width, 'secant range')
  energy = q**-6 - 2 * q**-3
  slope = f_pair(q) / 2
  def coef(m, k):
    return comb(m, k) * q**(m - k) if 0 <= k <= m else F(0)
  num = [int(k == 0) - 2 * coef(3, k) - energy * coef(6, k) - slope * coef(6, k - 1) for k in range(8)]
  req(num[0] == 0 and num[1] == 0, 'double zero')
  def lower(h):
    ans = []
    for i in range(7):
      a = sum(c * h**j * comb(6 - j, i - j) for j, c in enumerate(num[2:]) if j <= i)
      b = comb(6, i) * q**(6 - i) * (q + h)**i
      req(b > 0, 'secant den')
      ans.append((a * w_grid) // b)
    return F(min(ans), w_grid)
  left, right = lower(-width), lower(width + u)
  a = min(left, right) - F(1, w_grid)
  b = left if a >= 0 else right
  k = a * b / (b - a)
  req(a < min(left, right) and k >= 0 and k >= a, 'secant penalty')
  return F((slope * w_grid) // 1, w_grid), a, F(-((-k * w_grid) // 1), w_grid)
def verify_secant_ball(P, Z, Ro, gamma):
  mats = [[[100 * sum(z[i] * z[j] for z in Z) - (gamma if i == j else F(0)) for j in range(24)] for i in range(24)] for _ in range(8)]
  for i, j in combinations(range(8), 2):
    v = [P[i][c] - P[j][c] for c in range(3)]
    q = sum(x * x for x in v)
    slope, a, k = exact_secants(q, Ro)
    for t, M in enumerate(mats):
      c = slope - (2 * Ro * Ro * k if (t == i or t == j) else F(0))
      for x in range(3):
        for y in range(3):
          term = (c if x == y else F(0)) + 4 * a * v[x] * v[y]
          M[3*i+x][3*i+y] += term
          M[3*j+x][3*j+y] += term
          M[3*i+x][3*j+y] -= term
          M[3*j+x][3*i+y] -= term
  for M in mats:
    bareiss_pos_24(M)
def verify_convex_ball(P, Z, R, mu, eps_num, eps_den):
  w_d = 10**6; r2_2 = 2 * R * R
  d = F(1 + isqrt(r2_2.numerator * w_d * w_d // r2_2.denominator), w_d)
  req(d * d > 2 * R * R, 'd bound')
  H = [[100 * sum(z[i] * z[j] for z in Z) - (mu if i == j else F(0)) for j in range(24)] for i in range(24)]
  eps = F(eps_num, eps_den); w_q = 10**8
  for i, j in combinations(range(8), 2):
    v = [P[i][c] - P[j][c] for c in range(3)]
    q = sum(x * x for x in v)
    sq = F(1 + isqrt(q.numerator * w_q * w_q // q.denominator), w_q)
    req(sq * sq > q, 'sqrt(q) upper')
    gap = 2 * sq * d + d * d
    a, b = q - gap, q + gap
    req(a > 0, 'pair > 0')
    fl = min(f_pair(a), f_pair(b))
    if (20 * a**3 - 56) * (20 * b**3 - 56) > 0:
      c = min(g_pair(a), g_pair(b))
    else:
      lo_z, hi_z = a, b
      for _ in range(30):
        mz = (lo_z + hi_z) / 2
        if 5 * mz**3 < 14: lo_z = mz
        else: hi_z = mz
      c = 24 * (7 * hi_z**-8 - 4 * lo_z**-5)
    if c >= 0:
      lower = fl - ((1 - eps) / eps) * c * d * d
      along = (1 - eps) * c
    else:
      lower = fl + c * gap
      along = c
    for x in range(3):
      for y in range(3):
        h = (lower if x == y else F(0)) + along * v[x] * v[y]
        H[3*i+x][3*i+y] += h
        H[3*j+x][3*j+y] += h
        H[3*i+x][3*j+y] -= h
        H[3*j+x][3*i+y] -= h
  bareiss_pos_24(H)
def verify_local_certificate():
  t0 = time.monotonic()
  sc = 10**REF_DIGITS
  p = [F(x, sc) for x in REF_P_INT]
  P = [
    [F(0), F(0), F(0)],
    [p[0], F(0), F(0)],
    [p[1], p[2], F(0)],
    [p[3], p[4], F(0)],
    [p[5], p[6], -p[7]],
    [p[5], p[6],  p[7]],
    [p[8], p[9], -p[10]],
    [p[8], p[9],  p[10]],
  ]
  req(REF_LAM_INT**6 <= 2 * 10**(6 * LAM_DIGITS) < (REF_LAM_INT + 1)**6, 'lam^6 bracket')
  lam = F(REF_LAM_INT, 10**LAM_DIGITS)
  Z = [[] for _ in range(6)]
  for x, y, z in P:
    for row, blk in zip(Z, ((1,0,0),(0,1,0),(0,0,1),(0,-z,y),(z,0,-x),(-y,x,0))):
      row.extend(blk)
  E = F(0); U = F(0); grad = [F(0)] * 24
  P_g = [P[i] for i in PERM_GRAPH_TO_P]
  rows_g = [0] * 8
  for i, j in combinations(range(8), 2):
    v = [P[i][c] - P[j][c] for c in range(3)]
    q = sum(x * x for x in v)
    fv = f_pair(q)
    for c in range(3):
      grad[3*i+c] += fv * v[c]
      grad[3*j+c] -= fv * v[c]
    E += q**-6 - 2 * q**-3
    r2 = q * lam * lam
    U += 4 * (r2**-6 - r2**-3)
  for i, j in combinations(range(8), 2):
    q = sum((P_g[i][c] - P_g[j][c])**2 for c in range(3))
    if q > S8:
      rows_g[i] |= 1 << j; rows_g[j] |= 1 << i
  req(bytes(rows_g).hex() == RESERVED_HEX, 'reserved marked graph mismatch')
  G_lim = F(1, 10**202)
  req(sum(x * x for x in grad) < G_lim * G_lim, 'ambient gradient < 1e-202')
  req(E < -T8 and U < -T8, 'E(P) < -T8')
  Ro, gamma_o = F(15, 100), F(22, 25)
  Rm, gamma_m = F(3, 100), F(6, 1)
  R1, mu1 = F(1, 100), F(9, 2)
  R0, mu0 = F(1, 2000), F(19, 1)
  verify_secant_ball(P, Z, Ro, gamma_o)
  verify_secant_ball(P, Z, Rm, gamma_m)
  verify_convex_ball(P, Z, R1, mu1, 1, 20)
  verify_convex_ball(P, Z, R0, mu0, 1, 250)
  dE_sub = -T8 - E
  req(dE_sub > 0, 'sublevel slack')
  req(gamma_o * Rm * Rm - G_lim * Rm > dE_sub, 'Ro -> Rm contraction')
  req(gamma_m * R1 * R1 - G_lim * R1 > dE_sub, 'Rm -> R1 contraction')
  req(G_lim < mu1 * R0, 'R1 -> R0 contraction')
  loc_sc = 10**10
  P_loc = [[F((c * loc_sc + F(1, 2)) // 1, loc_sc) for c in row] for row in P_g]
  eps_loc = F(1, 10**8)
  err2 = sum((P_loc[i][c] - P_g[i][c])**2 for i in range(8) for c in range(3))
  req(err2 < eps_loc * eps_loc, 'P_loc rounding bound')
  sL = F(8944, 10000); sLd = F(8573, 10000); s2 = F(14143, 10000)
  req(sL * sL < L_GRAM and sLd * sLd < L_GRAM - DELTA and s2 * s2 > 2, 'sqrt brackets')
  req(s2 * DELTA / (D_MIN_LOC * (sL + sLd)) + eps_loc < Ro, 'Procrustes capture inside Ro')
  lower = E - G_lim * G_lim / (2 * mu0)
  def best_neg_rat_le(target, maxlen=400):
    x = -target
    req(x > 0, 'negative target expected')
    n, d = x.numerator, x.denominator
    p0, q0, p1, q1 = 0, 1, 1, 0
    best = None
    while True:
      a, r = divmod(n, d)
      p2, q2 = a * p1 + p0, a * q1 + q0
      s2 = f'-{p2}/{q2}'
      if len(s2) > maxlen:
        lj, hj, bj = 0, a - 1, -1
        while lj <= hj:
          mid = (lj + hj) // 2
          if len(f'-{mid * p1 + p0}/{mid * q1 + q0}') <= maxlen:
            bj = mid; lj = mid + 1
          else:
            hj = mid - 1
        if bj >= 1:
          pm, qm = bj * p1 + p0, bj * q1 + q0
          val = F(pm, qm)
          if val >= x and (best is None or val < best[0]):
            best = (val, f'-{pm}/{qm}')
        break
      val = F(p2, q2)
      if val >= x and (best is None or val < best[0]):
        best = (val, s2)
      p0, q0, p1, q1 = p1, q1, p2, q2
      if r == 0:
        break
      n, d = d, r
    req(best is not None, 'cf upper rational found')
    return best[1]
  power = 10**396
  L = (lower * power) // 1
  B = (U * power) // 1 + 1
  req(F(L, power) < lower <= min(E, U) and max(E, U) < F(B, power) and B - L == 1, '396-digit bracket')
  def render(v):
    return '-' + str(-v // power) + '.' + str(-v % power).zfill(396)
  lo_dec, hi_s = render(L), render(B)
  lo_cf = best_neg_rat_le(lower, 400)
  lo_s = lo_cf if F(lo_cf) > F(lo_dec) else lo_dec
  req(F(lo_s) < lower <= min(E, U) and max(E, U) < F(hi_s), 'exact rational bracket')
  req(len(lo_s) <= 400 and len(hi_s) <= 400, 'endpoint length <= 400')
  log(f"[Stage 1] Exact rational local 4-scale certificate & capture bridge PASSED (width={float(F(hi_s)-F(lo_s)):.3e}, {time.monotonic()-t0:.2f}s)")
  return lo_s, hi_s, P_loc
# ---------------- Exact graph enumeration & orbit symmetry ----------------
def canonical_graph(rows):
  n = len(rows)
  col = [r.bit_count() for r in rows]
  for _ in range(n):
    sig = [(col[i], tuple(sorted(col[j] for j in range(n) if (rows[i] >> j) & 1))) for i in range(n)]
    ids = {s: k for k, s in enumerate(sorted(set(sig)))}
    ncol = [ids[s] for s in sig]
    if ncol == col: break
    col = ncol
  groups = []
  for c in sorted(set(col)):
    g = tuple(i for i in range(n) if col[i] == c)
    twins = all((rows[i] | (1 << i) | (1 << j)) == (rows[j] | (1 << i) | (1 << j)) for i, j in combinations(g, 2))
    groups.append((g,) if twins else list(permutations(g)))
  best = None
  for parts in product(*groups):
    ord_v = sum(parts, ())
    cand = tuple(sum(1 << b for b, j in enumerate(ord_v) if (rows[i] >> j) & 1) for i in ord_v)
    if best is None or cand < best: best = cand
  return best
def enumerate_graphs(n_tot, max_deg, max_edges):
  gs = {(0,)}
  for n in range(1, n_tot):
    nxt = set()
    for g in gs:
      degs = [r.bit_count() for r in g]
      tot_e = sum(degs) // 2
      md = min(degs)
      for row in range(1 << n):
        d = row.bit_count()
        if d > max_deg or d > md + 1 or tot_e + d > max_edges: continue
        ok = True
        for j in range(n):
          dj = degs[j] + ((row >> j) & 1)
          if dj < d or dj > max_deg: ok = False; break
        if not ok: continue
        ext = tuple(g[j] | (((row >> j) & 1) << n) for j in range(n)) + (row,)
        nxt.add(canonical_graph(ext))
    gs = nxt
  return {bytes(g).hex(): g for g in gs}
def edge_group_n(rows, n, edges, e_idx):
  V = range(n)
  nbr = [{j for j in V if (rows[i] >> j) & 1} for i in V]
  cls = {}
  for i in V:
    sig = tuple(sorted((len(nbr[j]), len(nbr[i] & nbr[j])) for j in nbr[i]))
    cls.setdefault(sig, []).append(i)
  flat = sum(cls.values(), [])
  es = [(i, j) for i, j in edges if j in nbr[i]]
  maps = []
  for blk in product(*(permutations(g) for g in cls.values())):
    mp = dict(zip(flat, sum(blk, ())))
    if all(mp[j] in nbr[mp[i]] for i, j in es):
      maps.append(bytes(e_idx[mp[i], mp[j]] for i, j in edges))
  req(maps and bytes(range(len(edges))) in maps, 'automorphism group')
  return tuple(maps)
def orbit_split_m(lo_m, hi_m, k, mid_m, gr, is_short):
  pos = sorted({m[k] for m in gr})
  req(k in pos and lo_m[k] < mid_m < hi_m[k], 'orbit split bounds')
  req(all(lo_m[i] == lo_m[k] and hi_m[i] == hi_m[k] for i in pos), 'orbit invariance')
  fixed = gr if len(pos) == 1 else tuple(m for m in gr if m[k] == k)
  lL, hL = list(lo_m), list(hi_m); lR, hR = list(lo_m), list(hi_m)
  if is_short:
    hL[k] = mid_m
    for i in pos: lR[i] = mid_m
    return tuple(lL), tuple(hL), tuple(lR), tuple(hR), fixed, gr
  else:
    for i in pos: hL[i] = mid_m
    lR[k] = mid_m
    return tuple(lL), tuple(hL), tuple(lR), tuple(hR), gr, fixed
# ---------------- Exact structural bounds & edge-cap prover ----------------
def build_profile():
  knots = [(F('2.83'), F('0.693')), (F('3.15'), F('0.806')), (F('3.80'), F('0.910'))]
  s0 = F('0.91')
  for idx, (m, b) in enumerate(knots):
    req((m / 2)**3 > F(7, 4), 'concave knot')
    for i in range(1000):
      x = 1 + (m / 2 - 1) * i / 1000
      y = 1 + (m / 2 - 1) * (i + 1) / 1000
      req(loss(x) + loss(m - y) >= b, 'knot lower')
      if idx == 0:
        req(2 * (loss(x) - s0 * y) >= b - s0 * m, 'knot slope')
  lines = [(s0, knots[0][1] - s0 * knots[0][0])]
  for (x, y), (a, b) in zip(knots, knots[1:]):
    sl = (b - y) / (a - x)
    lines.append((sl, y - sl * x))
  lines.append((F(0), knots[-1][1]))
  S_max = F('2.121')
  def p2(m): return min(a * m + b for a, b in lines[:2])
  stack = [(F(1), F(1), S_max - 1, 0)]
  while stack:
    x, y, h, dep = stack.pop()
    if loss(x) + loss(y) >= p2(x + y + 2 * h): continue
    req(dep < 20, 'profile box')
    for dx, dy in product((0, h / 2), repeat=2):
      stack.append((x + dx, y + dy, h / 2, dep + 1))
  return tuple(lines)
@lru_cache(None)
def quad_cost(w, r):
  if w == 0: return F(0)
  a, b = F(0), F(1)
  for _ in range(18):
    z = (a + b) / 2
    if w * z**7 + 6 * r * (z**3 - 1) < 0: a = z
    else: b = z
  return w * a + r * loss(b)
def prove_diameter_7(lines):
  req(0 < Q7 < 1 < S7 < H7 and loss(Q7) > C7 and 6 * loss(S7) > C7, 'n7 thresholds')
  for comb_l in combinations_with_replacement(lines, 5):
    sls, ints = zip(*comb_l)
    W = sum(sls)
    tval = sum(quad_cost(2 * x * y / W, F(1)) for x, y in combinations(sls, 2)) if W else F(0)
    req(loss(H7) + W * H7 / 2 + sum(ints) + tval > C7, 'n7 diameter')
def prove_n8_caps(lines):
  req(T8 >= T_CAP and 0 < Q8 < 1 < S8 < H8, 'n8 thresholds')
  ell = loss(S8)
  req(loss(Q8) > C_CAP and 5 * ell > C_CAP and 11 * ell > 28 - T_CAP, 'n8 deg/edge caps')
  lines_ext = lines + ((F(0), 2 * ell),)
  deg_max = 4; edge_max = 10
  R = (1, 3, 5, 7, 10, 14, 20, 29, 41, 55, 75, 100)
  scale = 10**9
  @lru_cache(None)
  def budget_terms(x):
    y = loss(F(x, 100))
    return tuple((200 - j) * y * scale // 100 for j in R)
  @lru_cache(None)
  def terms(slopes):
    W = sum(slopes)
    ws = sorted(2 * x * y / W if W else F(0) for x, y in combinations(slopes, 2))
    vals = []
    for j in R:
      r = F(j, 100)
      v = [quad_cost(w, r) for w in ws]
      z = [sum(v) - 2 * C_CAP - r * (28 - T_CAP - 2 * C_CAP)]
      for w, pv in zip(ws, v):
        z.append(z[-1] + w * S8 + r * ell - pv)
      vals.append(tuple(t * scale // 1 for t in z))
    return list(zip(*vals))
  caps = {}
  for k in range(7):
    for d in range(7 - k):
      if k + 2 * d > 2 * (deg_max - 1): continue
      grps = [((0, 1), 6 - k - d), ((1, 2, 3), k), ((4,), d)]
      tests = []
      for a, b, c in product(*(combinations_with_replacement(i, n) for i, n in grps)):
        t = a + b + c
        sls = tuple(sorted(lines_ext[i][0] for i in t))
        tests.append((sum(sls) * scale // 200, sum(lines_ext[i][1] for i in t) * scale // 1, terms(sls)))
      for m in range(1 + min(15, edge_max - 1 - k - 2 * d)):
        def works(x):
          adj = budget_terms(x)
          for f, b, v in tests:
            if f * x + b + max(cv + av for cv, av in zip(v[m], adj)) <= 0:
              return False
          return True
        lo, hi = int(100 * S8), 760
        req(works(hi), f'n8 cap ({k},{d},{m})')
        while hi > lo + 1:
          mid = (hi + lo) // 2
          if works(mid): hi = mid
          else: lo = mid
        caps[(k, d, m)] = hi
  return caps
# ---------------- Exact integer/Fraction spectral & scalar certifier ----------------
def bareiss_count_above(M, limit, n):
  if limit - M[0][0] == 0: return None
  A = [[(limit if i == j else 0) - M[i][j] for j in range(n)] for i in range(n)]
  prev = 1; cnt = 0
  for k in range(n):
    rk = A[k]; piv = rk[k]
    if piv == 0: return None
    if (piv < 0) != (prev < 0): cnt += 1
    if k < n - 1:
      for i in range(k + 1, n):
        aki = rk[i]; ri = A[i]
        for j in range(i, n):
          q, r = divmod(piv * ri[j] - aki * rk[j], prev)
          if r != 0: raise ArithmeticError('bareiss exact')
          ri[j] = q
    prev = piv
  return cnt
def top3_sq(M, hints, n):
  tot = 0
  for idx in range(3):
    h = hints[idx]
    for sl in (2, 5, 13, 29, 61, 131, 263, 527, 1055, 4099, 16385, 65537):
      bnd = h + sl
      c = bareiss_count_above(M, bnd, n)
      if c is not None and c <= idx:
        tot += bnd * bnd
        break
    else:
      raise ArithmeticError('eigenvalue bound failed')
  return tot
def build_shifted_fast(d, centers, u, tau, n):
  V = range(n)
  s = sum(x * x for x in d)
  M = [[0]*n for _ in V]
  idx = 0
  for i in range(n - 1):
    di = d[i]; Mi = M[i]
    for j in range(i + 1, n):
      val = -di * centers[idx] * d[j]
      Mi[j] = val; M[j][i] = val; idx += 1
  v = [sum(M[i][j] * d[j] for j in V) for i in V]
  al = sum(d[i] * v[i] for i in V)
  ut = [400 * (u[i] + tau) for i in V]
  w = [ut[i] * d[i] for i in V]
  be = sum(d[i] * w[i] for i in V)
  s2 = s * s
  shifted = [[0]*n for _ in V]
  tr = 0
  for i in V:
    di = d[i]; vi = v[i]; wi = w[i]; Mi = M[i]; Si = shifted[i]
    ref_ii = -2 * s * di * vi + al * di * di
    sh_ii = s2 * ut[i] - 2 * s * di * wi + be * di * di
    Si[i] = ref_ii - sh_ii
    tr += ref_ii * (ref_ii - 2 * sh_ii)
    for j in range(i + 1, n):
      dj = d[j]
      ref_ij = s2 * Mi[j] - s * (di * v[j] + vi * dj) + al * di * dj
      sh_ij = -s * (di * w[j] + wi * dj) + be * di * dj
      val = ref_ij - sh_ij
      Si[j] = val; shifted[j][i] = val
      tr += 2 * ref_ij * (ref_ij - 2 * sh_ij)
  pen = s * tau * tau + sum((d[i] * u[i])**2 for i in V)
  return shifted, s, tr, pen
def bernstein(coeff, a, b):
  deg = len(coeff) - 1
  pw = [sum(coeff[j] * comb(j, i) * a**(j - i) for j in range(i, deg + 1)) * (b - a)**i for i in range(deg + 1)]
  return tuple(sum(pw[i] * F(comb(k, i), comb(deg, i)) for i in range(k + 1)) for k in range(deg + 1))
def de_casteljau(row):
  L, R = [row[0]], [row[-1]]
  while len(row) > 1:
    row = tuple((a + b) / 2 for a, b in zip(row, row[1:]))
    L.append(row[0]); R.append(row[-1])
  return tuple(L), tuple(reversed(R))
def ratio_floor(coeff, a, b):
  num = bernstein(coeff, a, b); den = bernstein([0]*6 + [1, 0, 0], a, b)
  heap = []
  def push(p, d):
    req(min(d) > 0, 'bernstein den')
    rs = [x / y for x, y in zip(p, d)]
    heappush(heap, (min(rs), p, d))
    return min(rs[0], rs[-1])
  up = push(num, den)
  while up - heap[0][0] > F(1, 10**10):
    _, p, d = heappop(heap)
    for np_, dp_ in zip(de_casteljau(p), de_casteljau(d)):
      up = min(up, push(np_, dp_))
  return heap[0][0]
@lru_cache(300000)
def support_exact(lo_m, hi_m, k, center, beta, eta, prod_d):
  A = (S_SC + eta) * W_SC
  B = (beta + 2 * eta) * W_SC
  E_c = eta * W_SC
  K = k * prod_d * prod_d
  lx3 = lo_m * lo_m * lo_m; lx6 = lx3 * lx3; lx7 = lx6 * lo_m
  rx3 = hi_m * hi_m * hi_m; rx6 = rx3 * rx3; rx7 = rx6 * hi_m
  if ((-6 * A * MD7 + 3 * B * lx3 * MD4) * MDS >= 2 * K * (lo_m * S_SC - center * M_DEN) * lx7
    or 42 * A * MD8 <= 12 * B * lx3 * MD5 + 2 * K * lx7 * lo_m):
    vlo = (GRID * ((A * MD6 - B * MD3 * lx3 + E_c * lx6) * MDS2 - K * (S_SC * lo_m - center * M_DEN)**2 * lx6)) // (Z_SC * lx6 * MDS2)
    vhi = (GRID * ((A * MD6 - B * MD3 * rx3 + E_c * rx6) * MDS2 - K * (S_SC * hi_m - center * M_DEN)**2 * rx6)) // (Z_SC * rx6 * MDS2)
    return vlo if vlo < vhi else vhi
  if 42 * A * MD8 > 12 * B * rx3 * MD5 + 2 * K * rx7 * hi_m:
    if (-6 * A * MD7 + 3 * B * rx3 * MD4) * MDS < 2 * K * (hi_m * S_SC - center * M_DEN) * rx7:
      return (GRID * ((A * MD6 - B * MD3 * rx3 + E_c * rx6) * MDS2 - K * (S_SC * hi_m - center * M_DEN)**2 * rx6)) // (Z_SC * rx6 * MDS2)
  lo_f = lo_m * 1e-6; hi_f = hi_m * 1e-6
  z = lo_f if lo_f > 0.78 else 0.78
  bf = B / A; kf = K / A; mf = center / S_SC
  for _ in range(12):
    z3 = z * z * z; z7 = z3 * z3 * z
    h = 42.0 - 12.0 * bf * z3 - 2.0 * kf * z7 * z
    if h <= 0.0: z = 0.5 * (lo_f + z); continue
    z = z - z * (-6.0 + 3.0 * bf * z3 - 2.0 * kf * (z - mf) * z7) / h
    if z < lo_f: z = lo_f
    elif z > hi_f: z = hi_f
  x = round(z * T_DEN)
  if lo_m * TRAT <= x <= hi_m * TRAT:
    x3 = x * x * x; x6 = x3 * x3; x7 = x6 * x
    if 42 * A * TD8 > 12 * B * x3 * TD5 + 2 * K * x7 * x:
      num = (-6 * A * TD7 + 3 * B * TD4 * x3) * TDS - 2 * K * (x * S_SC - center * T_DEN) * x7
      den = Z_SC * x7 * TDS
      if abs(num) * 1000 <= den:
        vx = (GRID * ((A * TD6 - B * TD3 * x3 + E_c * x6) * TDS2 - K * (S_SC * x - center * T_DEN)**2 * x6)) // (Z_SC * x6 * TDS2)
        pm = lo_m if num >= 0 else hi_m
        chg = (GRID * num * (pm * TRAT - x)) // (den * T_DEN)
        cand = vx + chg
        vhi = (GRID * ((A * MD6 - B * MD3 * rx3 + E_c * rx6) * MDS2 - K * (S_SC * hi_m - center * M_DEN)**2 * rx6)) // (Z_SC * rx6 * MDS2)
        return cand if cand < vhi else vhi
  lo_F, hi_F = F(lo_m, M_DEN), F(hi_m, M_DEN)
  a, b, e, c, m = F(A, Z_SC), F(B, Z_SC), F(E_c, Z_SC), F(K, Z_SC), F(center, S_SC)
  return (GRID * ratio_floor([a, 0, 0, -b, 0, 0, e - c * m * m, 2 * c * m, -c], lo_F, hi_F)) // 1
def exact_direct_margin(lo_m, hi_m, row, n, edges, T_val, C_val):
  E = n * (n - 1) // 2
  d = row[:n]; centers = row[n:n+E]; u = row[n+E:2*n+E]
  tau, k, beta = row[2*n+E], row[2*n+E+1], row[2*n+E+2]; r = row[2*n+E+3:]
  req(min(d) > 0 and min(r) >= 0 and k > 0 and beta >= SCALE, 'dual domain')
  sh, s, tr, pen = build_shifted_fast(d, centers, u, tau, n)
  ev = np.maximum(np.linalg.eigvalsh(np.array(sh, dtype=np.float64))[-3:][::-1], 0.0)
  top_sq = top3_sq(sh, (int(ev[0]), int(ev[1]), int(ev[2])), n)
  unit = 2 * 400 * s * s * SCALE
  rb = F(2 * (tr - top_sq), unit * unit) - F(pen, s * SCALE * SCALE)
  costs = 0
  for e_i, (i, j) in enumerate(edges):
    costs += support_exact(lo_m[e_i], hi_m[e_i], k, centers[e_i], beta, r[i] + r[j], d[i] * d[j])
  return (F(beta, SCALE) - 1) * T_val - C_val * F(sum(r), SCALE) + F(costs, GRID) + F(k, SCALE) * rb
def exact_localized_margin(lo_m, hi_m, row, edges, T_val, C_val, P_loc):
  req(len(row) == 56, 'loc len 56')
  d_int = row[:8]; centers = row[8:36]; u_int = row[36:44]
  tau_int, k, beta = row[44], row[45], row[46]; r = row[47:55]; aidx = row[55]
  req(0 <= aidx < len(ALPHAS), 'alpha idx')
  alpha = ALPHAS[aidx]
  d = [F(v, 20) for v in d_int]
  req(min(d) >= D_MIN_LOC and min(r) >= 0 and k > 0 and beta >= SCALE, 'loc domain')
  s = sum(v * v for v in d); V = range(8)
  J = [[(1 if i == j else 0) - d[i] * d[j] / s for j in V] for i in V]
  Y = [[sum(J[i][m] * d[m] * P_loc[m][c] for m in V) for c in range(3)] for i in V]
  A3 = [[sum(Y[i][a] * Y[i][b] for i in V) - (L_GRAM if a == b else F(0)) for b in range(3)] for a in range(3)]
  for p_i in range(3):
    req(A3[p_i][p_i] > 0, 'loc Gram pivot')
    for i in range(p_i + 1, 3):
      for j in range(p_i + 1, 3):
        A3[i][j] -= A3[i][p_i] * A3[p_i][j] / A3[p_i][p_i]
  Z = [[sum(Y[i][c] * Y[j][c] for c in range(3)) for j in V] for i in V]
  normZ2 = sum(Z[i][j] * Z[i][j] for i in V for j in V)
  costs = 0
  for e_i, (i, j) in enumerate(edges):
    costs += support_exact(lo_m[e_i], hi_m[e_i], k, centers[e_i], beta, r[i] + r[j], d_int[i] * d_int[j])
  A_m = [[F(0)]*8 for _ in V]
  for z, (i, j) in zip(centers, edges):
    A_m[i][j] = A_m[j][i] = -d[i] * d[j] * F(z, 2 * SCALE)
  u = [F(v, SCALE) for v in u_int]; tau = F(tau_int, SCALE)
  D_m = [[(u[i] + tau if i == j else F(0)) for j in V] for i in V]
  def mm(X, Y_):
    YT = list(zip(*Y_))
    return [[sum(a * b for a, b in zip(rr, cc)) for cc in YT] for rr in X]
  G0 = mm(mm(J, A_m), J); W = mm(mm(J, D_m), J)
  shifted = [[G0[i][j] - W[i][j] / 2 - alpha * Z[i][j] for j in V] for i in V]
  h_sc = 10**12
  S_int = [[(shifted[i][j] * h_sc) // 1 + (8 if i == j else 0) for j in V] for i in V]
  ev = np.maximum(np.linalg.eigvalsh(np.array(S_int, dtype=np.float64))[-3:][::-1], 0.0)
  f3_up = F(top3_sq(S_int, (int(ev[0]), int(ev[1]), int(ev[2])), 8), h_sc * h_sc)
  tr = sum(G0[i][j] * (G0[i][j] - W[i][j]) for i in V for j in V)
  pen = tau * tau + sum((x * y)**2 for x, y in zip(d, u)) / s
  rank = 2 * tr - pen + 2 * alpha * (DELTA * DELTA - normZ2) - 2 * f3_up / (1 - alpha)
  return (F(beta, SCALE) - 1) * T_val - C_val * F(sum(r), SCALE) + F(costs, GRID) + F(k, SCALE) * rank
# ---------------- Untrusted NumPy wavefront dual proposer ----------------
def seed_batch_n(lo, hi, n, S_mark, kind):
  L = len(lo); II, JJ = np.triu_indices(n, 1); EI = np.eye(n)[II] + np.eye(n)[JJ]
  mk = lo >= S_mark - 1e-9
  if kind == 0:
    dtab = np.array([1.35, 1.20, 0.90, 0.55, 0.42])
    d = dtab[np.minimum(mk @ EI, 4).astype(int)]
    d = d / np.sqrt((d * d).mean(1, keepdims=True))
    M = np.where(mk, lo + 0.33 * (hi - lo), np.where(hi - lo > 1.1, 1.15, lo + 0.40 * (hi - lo)))
    return np.c_[M, np.full((L, n), -0.22), np.full(L, -0.20), np.full(L, 1.0), np.full(L, 2.0), np.zeros((L, n)), d]
  else:
    M = np.where(mk, 0.5 * (lo + hi), 1.30)
    u = -0.4 + 0.18 * (mk @ EI - mk.sum(1)[:, None] / 4.0)
    return np.c_[M, u, np.full(L, -0.4), np.full(L, 2.5), np.full(L, 1.8), np.zeros((L, n)), np.ones((L, n))]
def ascent_fast_n(lo, hi, n, S_mark, Q_lo, T_f, C_f, n_it, vv, free=True, sscale=1.0, dmin=0.05):
  L = len(lo); E = n * (n - 1) // 2
  if L == 0: return vv.copy()
  II, JJ = np.triu_indices(n, 1); EI = np.eye(n)[II] + np.eye(n)[JJ]; DIAG = np.arange(n)
  mask = lo >= S_mark - 1e-9
  i_u = E; i_ta = E + n; i_K = i_ta + 1; i_be = i_K + 1; i_r = i_be + 1; i_d = i_r + n
  inv_l3 = 1.0 / (lo * lo * lo); inv_h3 = 1.0 / (hi * hi * hi)
  z = np.clip(np.full((L, E), 0.85), lo, hi)
  H = np.empty((L, n, n))
  G = np.zeros((L, n, n))
  if not free:
    stepv = sscale * np.c_[np.where(mask, 0.041, 0.029),
               np.tile(np.r_[np.full(n, 0.026), 0.016, 0.064, 0.018, np.full(n, 0.040)], (L, 1))]
    v_cur = vv[:, :i_d].copy(); d = vv[:, i_d:]
    a = d * d; s = a.sum(1, keepdims=True); inv_s = 1.0 / s; inv_s0 = inv_s[:, 0]; ds = d * inv_s
    dd = d[:, II] * d[:, JJ]; inv_dd = 2.0 / dd; w_e = dd * dd
    inv_a = 1.0 / a; s_inv_a = s * inv_a; a_inv_s = a * inv_s
    best = np.full(L, -1e9); bestv = v_cur.copy()
    mom = np.zeros_like(v_cur); mom2 = np.zeros_like(v_cur); grad = np.empty_like(v_cur)
    for it in range(n_it):
      M = v_cur[:, :E]; u = v_cur[:, i_u:i_ta]; ta = v_cur[:, i_ta]
      K = v_cur[:, i_K:i_be]; be = v_cur[:, i_be:i_r]; r = v_cur[:, i_r:i_d]
      Ge = M * dd
      G[:, II, JJ] = Ge; G[:, JJ, II] = Ge
      gv = (G @ d[:, :, None])[:, :, 0]
      al = (d * gv).sum(1, keepdims=True) * inv_s
      ut = u + ta[:, None]
      vc = gv + ut * d
      gc = (d * vc).sum(1, keepdims=True) * inv_s
      H[:] = G
      H[:, DIAG, DIAG] = ut
      H -= ds[:, :, None] * vc[:, None, :]
      H -= vc[:, :, None] * ds[:, None, :]
      H += (gc * ds)[:, :, None] * d[:, None, :]
      H *= -0.5
      vals, vec = np.linalg.eigh(H)
      vals = np.maximum(vals[:, -3:], 0.0)
      X = vec[:, :, -3:] * np.sqrt(vals)[:, None, :]
      Ghat = X @ X.swapaxes(1, 2)
      gh_diag = (X * X).sum(2)
      dx = gh_diag * inv_a
      Qhat = dx[:, II] + dx[:, JJ] - Ghat[:, II, JJ] * inv_dd
      g0_diag = ds * (gv - 0.5 * al * d)
      tr_g0_sq2 = (Ge * Ge).sum(1) - (gv * gv).sum(1) * inv_s0 + 0.5 * al[:, 0] * al[:, 0]
      dist = tr_g0_sq2 - 2.0 * (g0_diag * ut).sum(1) - 2.0 * (vals * vals).sum(1) - ta * ta - (u * u * a_inv_s).sum(1)
      eta = r[:, II] + r[:, JJ]; A = 1.0 + eta; B = be + 2.0 * eta; Kw = K * w_e
      z = np.clip(z, Q_lo, 1.42)
      for _ in range(1 if it else 5):
        z3 = z * z * z; z7 = z3 * z3 * z
        z = np.clip(z - z * (-6.0 * A + 3.0 * B * z3 - 2.0 * Kw * z7 * (z - M))
              / np.maximum(42.0 * A - 12.0 * B * z3 - 2.0 * Kw * z7 * z, 0.01), Q_lo, 1.42)
      zc = np.clip(z, lo, hi); inv_c3 = 1.0 / (zc * zc * zc)
      fc = inv_c3 * (A * inv_c3 - B) + eta - Kw * (zc - M)**2
      fh = inv_h3 * (A * inv_h3 - B) + eta - Kw * (hi - M)**2
      fl = inv_l3 * (A * inv_l3 - B) + eta - Kw * (lo - M)**2
      c_lt_h = fc < fh; q = np.where(c_lt_h, zc, hi); q3 = np.where(c_lt_h, inv_c3, inv_h3); m_ch = np.where(c_lt_h, fc, fh)
      l_lt = fl < m_ch; q = np.where(l_lt, lo, q); q3 = np.where(l_lt, inv_l3, q3)
      sc = np.where(l_lt, fl, m_ch).sum(1) + K[:, 0] * dist + (be[:, 0] - 1.0) * T_f - r.sum(1) * C_f
      bet = sc > best; bestv[bet] = v_cur[bet]; best[bet] = sc[bet]
      de = gh_diag - g0_diag; y = de * s_inv_a; b_tr = de.sum(1, keepdims=True)
      g_ = y - u; gbar = (g_ * a_inv_s).sum(1, keepdims=True); M2 = q - M
      grad[:, :E] = q - Qhat + (g_[:, II] + g_[:, JJ] - gbar + b_tr - ta[:, None]) * inv_s
      grad[:, i_u:i_ta] = de - u * a_inv_s
      grad[:, i_ta] = b_tr[:, 0] - ta
      grad[:, i_K] = dist - (w_e * M2 * M2).sum(1)
      grad[:, i_be] = T_f - q3.sum(1)
      grad[:, i_r:i_d] = (1.0 - q3)**2 @ EI - C_f
      mom *= 0.85; mom += 0.15 * grad
      mom2 *= 0.96; mom2 += 0.04 * grad * grad
      v_cur += stepv * mom / (np.sqrt(mom2) + 1e-8) * (1.0 - it / n_it)**1.4
      v_cur[:, i_K] = np.clip(v_cur[:, i_K], 0.02, 30.0)
      v_cur[:, i_be] = np.clip(v_cur[:, i_be], 1.0, 3.5)
      v_cur[:, i_r:i_d] = np.maximum(v_cur[:, i_r:i_d], 0.0)
    return np.c_[bestv, d]
  stepv = sscale * np.c_[np.where(mask, 0.041, 0.029),
             np.tile(np.r_[np.full(n, 0.026), 0.016, 0.064, 0.018, np.full(n, 0.040), np.full(n, 0.022)], (L, 1))]
  vv = vv.copy(); best = np.full(L, -1e9); bestv = vv.copy()
  mom = np.zeros_like(vv); mom2 = np.zeros_like(vv); grad = np.empty_like(vv)
  direct = np.zeros((L, n, n)); Rm = np.zeros((L, n, n))
  for it in range(n_it):
    M = vv[:, :E]; u = vv[:, i_u:i_ta]; ta = vv[:, i_ta]
    K = vv[:, i_K:i_be]; be = vv[:, i_be:i_r]; r = vv[:, i_r:i_d]; d = vv[:, i_d:]
    a = d * d; s = a.sum(1, keepdims=True); inv_s = 1.0 / s; inv_s0 = inv_s[:, 0]; ds = d * inv_s
    dd = d[:, II] * d[:, JJ]; w_e = dd * dd
    Ge = M * dd
    G[:, II, JJ] = Ge; G[:, JJ, II] = Ge
    gv = (G @ d[:, :, None])[:, :, 0]
    al = (d * gv).sum(1, keepdims=True) * inv_s
    ut = u + ta[:, None]
    vc = gv + ut * d
    gc = (d * vc).sum(1, keepdims=True) * inv_s
    H[:] = G
    H[:, DIAG, DIAG] = ut
    H -= ds[:, :, None] * vc[:, None, :]
    H -= vc[:, :, None] * ds[:, None, :]
    H += (gc * ds)[:, :, None] * d[:, None, :]
    H *= -0.5
    vals, vec = np.linalg.eigh(H)
    vals = np.maximum(vals[:, -3:], 0.0)
    X = vec[:, :, -3:] * np.sqrt(vals)[:, None, :]
    Ghat = X @ X.swapaxes(1, 2)
    gh_diag = (X * X).sum(2)
    dx = gh_diag / a
    Qhat = dx[:, II] + dx[:, JJ] - 2.0 * Ghat[:, II, JJ] / dd
    g0_diag = ds * (gv - 0.5 * al * d)
    tr_g0_sq2 = (Ge * Ge).sum(1) - (gv * gv).sum(1) * inv_s0 + 0.5 * al[:, 0] * al[:, 0]
    dist = tr_g0_sq2 - 2.0 * (g0_diag * ut).sum(1) - 2.0 * (vals * vals).sum(1) - ta * ta - (u * u * a).sum(1) * inv_s0
    eta = r[:, II] + r[:, JJ]; A = 1.0 + eta; B = be + 2.0 * eta; Kw = K * w_e
    z = np.clip(z, Q_lo, 1.42)
    for _ in range(1 if it else 5):
      z3 = z * z * z; z7 = z3 * z3 * z
      z = np.clip(z - z * (-6.0 * A + 3.0 * B * z3 - 2.0 * Kw * z7 * (z - M))
            / np.maximum(42.0 * A - 12.0 * B * z3 - 2.0 * Kw * z7 * z, 0.01), Q_lo, 1.42)
    zc = np.clip(z, lo, hi); inv_c3 = 1.0 / (zc * zc * zc)
    fc = inv_c3 * (A * inv_c3 - B) + eta - Kw * (zc - M)**2
    fh = inv_h3 * (A * inv_h3 - B) + eta - Kw * (hi - M)**2
    fl = inv_l3 * (A * inv_l3 - B) + eta - Kw * (lo - M)**2
    c_lt_h = fc < fh; q = np.where(c_lt_h, zc, hi); q3 = np.where(c_lt_h, inv_c3, inv_h3); m_ch = np.where(c_lt_h, fc, fh)
    l_lt = fl < m_ch; q = np.where(l_lt, lo, q); q3 = np.where(l_lt, inv_l3, q3)
    sc = np.where(l_lt, fl, m_ch).sum(1) + K[:, 0] * dist + (be[:, 0] - 1.0) * T_f - r.sum(1) * C_f
    bet = sc > best; bestv[bet] = vv[bet]; best[bet] = sc[bet]
    de = gh_diag - g0_diag; y = de * s / a; b_tr = de.sum(1, keepdims=True)
    g_ = y - u; gbar = (g_ * a).sum(1, keepdims=True) * inv_s; M1 = Qhat - M; M2 = q - M
    direct[:, II, JJ] = M1 * M1 - M2 * M2; direct[:, JJ, II] = direct[:, II, JJ]
    Rm[:, II, JJ] = M1; Rm[:, JJ, II] = M1; ag = a * g_
    da = ((direct @ a[:, :, None])[:, :, 0] - g_ * g_ * inv_s
       - 2.0 * ((Rm @ ag[:, :, None])[:, :, 0] - gbar * y) * inv_s
       + (ag * g_).sum(1, keepdims=True) * (inv_s * inv_s) - 2.0 * (b_tr - ta[:, None]) * y * inv_s)
    da -= (da * a).sum(1, keepdims=True) * inv_s
    grad[:, :E] = q - Qhat + (g_[:, II] + g_[:, JJ] - gbar + b_tr - ta[:, None]) * inv_s
    grad[:, i_u:i_ta] = de - u * a * inv_s
    grad[:, i_ta] = b_tr[:, 0] - ta
    grad[:, i_K] = dist - (w_e * M2 * M2).sum(1)
    grad[:, i_be] = T_f - q3.sum(1)
    grad[:, i_r:i_d] = (1.0 - q3)**2 @ EI - C_f
    grad[:, i_d:] = da * d
    mom *= 0.85; mom += 0.15 * grad
    mom2 *= 0.96; mom2 += 0.04 * grad * grad
    vv += stepv * mom / (np.sqrt(mom2) + 1e-8) * (1.0 - it / n_it)**1.4
    vv[:, i_K] = np.clip(vv[:, i_K], 0.02, 30.0)
    vv[:, i_be] = np.clip(vv[:, i_be], 1.0, 3.5)
    vv[:, i_r:i_d] = np.maximum(vv[:, i_r:i_d], 0.0)
    vv[:, i_d:] = np.clip(vv[:, i_d:], dmin, 2.0)
    vv[:, i_d:] /= np.sqrt((vv[:, i_d:]**2).mean(1, keepdims=True))
  return bestv
def to_grid_n(v, n, dmin=0.05):
  E = n * (n - 1) // 2; i_d = E + 2 * n + 3; i_K = E + n + 1; i_be = i_K + 1; i_r = i_be + 1
  g = v.copy()
  g[:, i_d:] = np.maximum(np.rint(20.0 * g[:, i_d:]), round(20 * dmin)) / 20.0
  g[:, :i_d] = np.rint(1e5 * g[:, :i_d]) / 1e5
  g[:, i_K] = np.maximum(g[:, i_K], 1e-5); g[:, i_be] = np.maximum(g[:, i_be], 1.0)
  g[:, i_r:i_d] = np.maximum(g[:, i_r:i_d], 0.0)
  return g
def run_batched_n(lo, hi, init_v, n, S_mark, Q_lo, T_f, C_f, n1, n2, s1=1.0, s2=0.3, dmin=0.05, chunk=1024):
  E = n * (n - 1) // 2; i_d = E + 2 * n + 3
  out = np.empty((len(lo), init_v.shape[1]))
  for c0 in range(0, len(lo), chunk):
    l_, h_, v_ = lo[c0:c0+chunk], hi[c0:c0+chunk], init_v[c0:c0+chunk]
    if n1 > 0: v_ = ascent_fast_n(l_, h_, n, S_mark, Q_lo, T_f, C_f, n1, v_, free=True, sscale=s1, dmin=dmin)
    v_[:, i_d:] = np.maximum(np.rint(20.0 * v_[:, i_d:]), round(20 * dmin)) / 20.0
    if n2 > 0: v_ = ascent_fast_n(l_, h_, n, S_mark, Q_lo, T_f, C_f, n2, v_, free=False, sscale=s2, dmin=dmin)
    out[c0:c0+chunk] = to_grid_n(v_, n, dmin=dmin)
  return out
def float_to_int_row(vec, n):
  E = n * (n - 1) // 2; D = E + 3 * n + 3
  d_i = [max(1, int(round(vec[D - n + i] * 20.0))) for i in range(n)]
  rest = [int(round(vec[i] * 1e5)) for i in range(D - n)]
  rest[E + n + 1] = max(1, rest[E + n + 1])
  rest[E + n + 2] = max(SCALE, rest[E + n + 2])
  for i in range(E + n + 3, D - n): rest[i] = max(0, rest[i])
  return tuple(d_i + rest)
def rescue_leaf_exact(lo_m, hi_m, init_vec, n, edges, S_mark, Q_lo, T_val, C_val, depth=0):
  T_f, C_f = float(T_val), float(C_val)
  lo_a = np.array([lo_m], dtype=np.float64) * 1e-6
  hi_a = np.array([hi_m], dtype=np.float64) * 1e-6
  if init_vec is not None:
    v = run_batched_n(lo_a, hi_a, init_vec[None, :], n, S_mark, Q_lo, T_f, C_f, 0, 120, 0.0, 0.15, 0.05)
    if exact_direct_margin(lo_m, hi_m, float_to_int_row(v[0], n), n, edges, T_val, C_val) > 0:
      return
  for n1, n2, sk, s1, s2, dm in ((300, 90, 0, 2.2, 0.30, 0.05), (300, 90, 1, 2.2, 0.30, 0.05), (900, 250, 0, 2.5, 0.25, 0.05), (1200, 300, 1, 2.5, 0.25, 0.05), (1600, 400, 0, 1.5, 0.18, 0.05), (800, 200, 1, 2.0, 0.25, 0.40)):
    v = run_batched_n(lo_a, hi_a, seed_batch_n(lo_a, hi_a, n, S_mark, sk), n, S_mark, Q_lo, T_f, C_f, n1, n2, s1, s2, dm)
    if exact_direct_margin(lo_m, hi_m, float_to_int_row(v[0], n), n, edges, T_val, C_val) > 0:
      return
  req(depth < 8, 'leaf certification failed after rescue')
  k = max(range(len(lo_m)), key=lambda e: hi_m[e] - lo_m[e])
  mid = (lo_m[k] + hi_m[k]) // 2
  req(lo_m[k] < mid < hi_m[k], 'cannot split leaf')
  lL, hL = list(lo_m), list(hi_m); hL[k] = mid
  lR, hR = list(lo_m), list(hi_m); lR[k] = mid
  rescue_leaf_exact(tuple(lL), tuple(hL), None, n, edges, S_mark, Q_lo, T_val, C_val, depth + 1)
  rescue_leaf_exact(tuple(lR), tuple(hR), None, n, edges, S_mark, Q_lo, T_val, C_val, depth + 1)
def fast_lb_n(lo, hi, vv, n, Q_lo, T_f, C_f):
  L = len(lo)
  if L == 0:
    return np.empty(0, dtype=np.float64)
  E = n * (n - 1) // 2; D = E + 3 * n + 3; i_d = D - n
  II, JJ = np.triu_indices(n, 1); DIAG = np.arange(n)
  out = np.empty(L, dtype=np.float64)
  for c0 in range(0, L, 2048):
    l = lo[c0:c0+2048]; h = hi[c0:c0+2048]; v = vv[c0:c0+2048]
    M = v[:, :E]; u = v[:, E:E+n]; ta = v[:, E+n]
    K = v[:, E+n+1:E+n+2]; be = v[:, E+n+2:E+n+3]; r = v[:, E+n+3:i_d]; d = v[:, i_d:]
    a = d * d; s = a.sum(1, keepdims=True); inv_s = 1.0 / s; inv_s0 = inv_s[:, 0]; ds = d * inv_s
    dd = d[:, II] * d[:, JJ]; w_e = dd * dd; a_inv_s = a * inv_s
    Ge = M * dd
    G = np.zeros((len(l), n, n))
    G[:, II, JJ] = Ge; G[:, JJ, II] = Ge
    gv = (G @ d[:, :, None])[:, :, 0]
    al = (d * gv).sum(1, keepdims=True) * inv_s
    ut = u + ta[:, None]; vc = gv + ut * d; gc = (d * vc).sum(1, keepdims=True) * inv_s
    H = G.copy(); H[:, DIAG, DIAG] = ut
    H -= ds[:, :, None] * vc[:, None, :]; H -= vc[:, :, None] * ds[:, None, :]
    H += (gc * ds)[:, :, None] * d[:, None, :]; H *= -0.5
    vals = np.maximum(np.linalg.eigvalsh(H)[:, -3:], 0.0)
    g0_diag = ds * (gv - 0.5 * al * d)
    tr_g0_sq2 = (Ge * Ge).sum(1) - (gv * gv).sum(1) * inv_s0 + 0.5 * al[:, 0] * al[:, 0]
    dist = tr_g0_sq2 - 2.0 * (g0_diag * ut).sum(1) - 2.0 * (vals * vals).sum(1) - ta * ta - (u * u * a_inv_s).sum(1)
    eta = r[:, II] + r[:, JJ]; A = 1.0 + eta; B = be + 2.0 * eta; Kw = K * w_e
    z = np.clip(np.full_like(l, 0.90), Q_lo, 1.42)
    for _ in range(6):
      z3 = z * z * z; z7 = z3 * z3 * z
      z = np.clip(z - z * (-6.0 * A + 3.0 * B * z3 - 2.0 * Kw * z7 * (z - M))
            / np.maximum(42.0 * A - 12.0 * B * z3 - 2.0 * Kw * z7 * z, 0.01), Q_lo, 1.42)
    zc = np.clip(z, l, h)
    inv_c3 = 1.0 / (zc * zc * zc); inv_l3 = 1.0 / (l * l * l); inv_h3 = 1.0 / (h * h * h)
    fc = inv_c3 * (A * inv_c3 - B) + eta - Kw * (zc - M)**2
    fh = inv_h3 * (A * inv_h3 - B) + eta - Kw * (h - M)**2
    fl = inv_l3 * (A * inv_l3 - B) + eta - Kw * (l - M)**2
    out[c0:c0+2048] = np.minimum(np.minimum(fc, fh), fl).sum(1) + K[:, 0] * dist + (be[:, 0] - 1.0) * T_f - r.sum(1) * C_f
  return out
def verify_forest(n, graphs_dict, root_fn, split_is_short_fn, pivs_b85, warm_b85, hard_b85, loc_idx_b85, st_loc_b85, S_mark, Q_lo, T_val, C_val, P_loc=None):
  t0 = time.monotonic()
  edges = tuple(combinations(range(n), 2))
  E = len(edges); D = E + 3 * n + 3
  e_idx = {(i, j): e for e, (i, j) in enumerate(edges)}
  e_idx.update({(j, i): e for e, (i, j) in enumerate(edges)})
  pivs = dec_blob(pivs_b85, 1)
  los, his, leaf_keys = [], [], []
  p_pos = 0
  for key in sorted(graphs_dict.keys()):
    rows = graphs_dict[key]
    marked = tuple((rows[i] >> j) & 1 for i, j in edges)
    lo0, hi0 = root_fn(rows, marked)
    gr0 = edge_group_n(rows, n, edges, e_idx)
    stack = [(lo0, hi0, gr0)]
    while stack:
      lm, hm, gr = stack.pop()
      req(p_pos < len(pivs), 'pivots stream exhausted')
      p = pivs[p_pos]; p_pos += 1
      if p == E:
        los.append(lm); his.append(hm); leaf_keys.append(key)
      else:
        req(0 <= p < E, f'bad pivot {p}')
        mid = (lm[p] + hm[p]) // 2
        lL, hL, lR, hR, gL, gR = orbit_split_m(lm, hm, p, mid, gr, split_is_short_fn(key, marked[p]))
        stack.append((lR, hR, gR))
        stack.append((lL, hL, gL))
  req(p_pos == len(pivs), 'unused pivot bytes')
  N = len(los)
  is_loc = np.zeros(N, dtype=bool)
  st_loc_rows = {}
  if loc_idx_b85:
    deltas = dec_uvarints(dec_blob(loc_idx_b85))
    loc_idx = np.cumsum(deltas, dtype=np.int64)
    nl = len(loc_idx)
    is_loc[loc_idx] = True
    st_loc_flat = dec_varints(dec_blob(st_loc_b85, 3))
    req(len(st_loc_flat) == nl * (D + 1), 'stored loc length')
    for pos, li in enumerate(loc_idx):
      li_i = int(li)
      req(leaf_keys[li_i] == RESERVED_HEX, 'localized leaf outside reserved class')
      if str(pos) in LOC_OVERRIDES:
        st_loc_rows[li_i] = tuple(LOC_OVERRIDES[str(pos)])
      else:
        st_loc_rows[li_i] = tuple(
          st_loc_flat[c * nl + pos] if (c < n or c == D) else st_loc_flat[c * nl + pos] * LOC_QDIV
          for c in range(D + 1)
        )
  is_warm = np.zeros(N, dtype=bool)
  is_hard = np.zeros(N, dtype=bool)
  if warm_b85:
    is_warm = np.unpackbits(np.frombuffer(dec_blob(warm_b85), dtype=np.uint8))[:N].astype(bool)
    if hard_b85:
      nw_idx = np.nonzero(~is_warm)[0]
      hbits = np.unpackbits(np.frombuffer(dec_blob(hard_b85, 2), dtype=np.uint8))[:len(nw_idx)].astype(bool)
      is_hard[nw_idx[hbits & (~is_loc[nw_idx])]] = True
  is_cold = (~is_warm) & (~is_hard) & (~is_loc)
  direct_mask = ~is_loc
  T_f, C_f = float(T_val), float(C_val)
  lo_arr = np.array(los, dtype=np.float64) * 1e-6
  hi_arr = np.array(his, dtype=np.float64) * 1e-6
  sol = np.zeros((N, D), dtype=np.float64)
  best_lb = np.full(N, -1e9, dtype=np.float64)
  solved = is_loc.copy()
  thr = 2e-5
  def update(idx, rv):
    lb = fast_lb_n(lo_arr[idx], hi_arr[idx], rv, n, Q_lo, T_f, C_f)
    imp = lb > best_lb[idx]
    if imp.any():
      sol[idx[imp]] = rv[imp]; best_lb[idx[imp]] = lb[imp]
    ok = lb > thr
    if ok.any():
      solved[idx[ok]] = True
    return int(ok.sum())
  def warm_tier(max_w, n1, n2, s1, s2, only_zero=False):
    tried = np.zeros(N, dtype=bool)
    for _ in range(max_w):
      alive = (~solved) & (~tried)
      if not alive.any():
        break
      l_ok = np.zeros(N, dtype=bool); l_ok[1:] = solved[:-1] & direct_mask[:-1] & alive[1:]
      r_ok = np.zeros(N, dtype=bool); r_ok[:-1] = solved[1:] & direct_mask[1:] & alive[:-1]
      ul = np.nonzero(l_ok)[0]; ur = np.nonzero(r_ok & ~l_ok)[0]
      if len(ul) + len(ur) == 0:
        break
      cand = np.concatenate([ul, ur])
      tried[cand] = True
      iv = np.empty((len(cand), D), dtype=np.float64)
      iv[:len(ul)] = sol[ul - 1]; iv[len(ul):] = sol[ur + 1]
      if only_zero:
        g = update(cand, iv)
      else:
        g = update(cand, run_batched_n(lo_arr[cand], hi_arr[cand], iv, n, S_mark, Q_lo, T_f, C_f, n1, n2, s1, s2, 0.05))
      if g == 0:
        break
  if n == 7:
    i_d = D - n
    for lk, r in json.loads(dec_blob(N7_OV_B85).decode()).items():
      li_ = int(lk)
      sol[li_, :i_d] = np.array(r[n:D], dtype=np.float64) * 1e-5
      sol[li_, i_d:] = np.array(r[:n], dtype=np.float64) / 20.0
      solved[li_] = True
    for n1, n2, sk, s1, s2, use_p in (
      (120, 35, 0, 2.5, 0.40, False),
      (120, 35, 1, 2.4, 0.40, False),
      (300, 80, 0, 2.0, 0.30, False),
      (600, 180, 0, 1.6, 0.25, False),
      (600, 180, 1, 1.6, 0.25, False),
      (0, 400, 0, 0.0, 0.12, True),
    ):
      rem = np.nonzero(~solved)[0]
      if len(rem) == 0:
        break
      iv = sol[rem] if use_p else seed_batch_n(lo_arr[rem], hi_arr[rem], n, S_mark, sk)
      update(rem, run_batched_n(lo_arr[rem], hi_arr[rem], iv, n, S_mark, Q_lo, T_f, C_f, n1, n2, s1, s2, 0.05))
  else:
    i_d = D - n
    for lk, r in N8_OV_F.items():
      li_ = int(lk)
      sol[li_, :i_d] = np.array(r[n:D], dtype=np.float64) * 1e-5
      sol[li_, i_d:] = np.array(r[:n], dtype=np.float64) / 20.0
      solved[li_] = True
    if N8_OV_D:
      dk = [int(k) for k in N8_OV_D]
      d_arr = np.array(dk, dtype=np.int64)
      iv_d = seed_batch_n(lo_arr[d_arr], hi_arr[d_arr], n, S_mark, 0)
      for bi, lk in enumerate(dk):
        iv_d[bi, -n:] = np.array(N8_OV_D[str(lk)], dtype=np.float64) / 20.0
      update(d_arr, run_batched_n(lo_arr[d_arr], hi_arr[d_arr], iv_d, n, S_mark, Q_lo, T_f, C_f, 0, 600, 0.0, 0.8, 0.05))
    c_idx = np.nonzero(is_cold)[0]
    for n1, n2, sk, s1, s2 in ((85, 22, 0, 2.9, 0.40), (185, 42, 0, 1.8, 0.30), (400, 100, 0, 1.8, 0.28)):
      rem = c_idx[~solved[c_idx]]
      if len(rem) == 0:
        break
      update(rem, run_batched_n(lo_arr[rem], hi_arr[rem], seed_batch_n(lo_arr[rem], hi_arr[rem], n, S_mark, sk), n, S_mark, Q_lo, T_f, C_f, n1, n2, s1, s2, 0.05))
    log(f"[N={n}] P1 cold: {int(solved.sum()-is_loc.sum())}/{int(direct_mask.sum())} ({time.monotonic()-t0:.1f}s)")
    h_idx = np.nonzero(is_hard)[0]
    for n1, n2, sk, s1, s2, use_p in ((400, 100, 0, 1.8, 0.28, False), (400, 100, 1, 1.8, 0.28, False), (400, 150, 0, 1.0, 0.20, True)):
      rem = h_idx[~solved[h_idx]]
      if len(rem) == 0:
        break
      iv = sol[rem] if use_p else seed_batch_n(lo_arr[rem], hi_arr[rem], n, S_mark, sk)
      update(rem, run_batched_n(lo_arr[rem], hi_arr[rem], iv, n, S_mark, Q_lo, T_f, C_f, n1, n2, s1, s2, 0.05))
    log(f"[N={n}] P2 hard: {int(solved.sum()-is_loc.sum())}/{int(direct_mask.sum())} ({time.monotonic()-t0:.1f}s)")
    warm_tier(20, 0, 0, 0.0, 0.0, True)
    warm_tier(20, 0, 24, 0.0, 2.0)
    warm_tier(20, 42, 14, 1.6, 0.36)
    warm_tier(20, 115, 25, 1.3, 0.30)
    log(f"[N={n}] P3 warm: {int(solved.sum()-is_loc.sum())}/{int(direct_mask.sum())} ({time.monotonic()-t0:.1f}s)")
    for n1, n2, sk, s1, s2, use_p in (
      (200, 50, 0, 1.8, 0.30, False),
      (500, 130, 0, 1.6, 0.25, False),
      (600, 150, 1, 1.6, 0.25, False),
      (1200, 300, 1, 2.5, 0.25, False),
      (600, 250, 0, 1.0, 0.18, True),
    ):
      rem = np.nonzero(~solved)[0]
      if len(rem) == 0:
        break
      iv = sol[rem] if use_p else seed_batch_n(lo_arr[rem], hi_arr[rem], n, S_mark, sk)
      g = update(rem, run_batched_n(lo_arr[rem], hi_arr[rem], iv, n, S_mark, Q_lo, T_f, C_f, n1, n2, s1, s2, 0.05))
      if g > 0:
        warm_tier(10, 42, 14, 1.6, 0.36)
      log(f"[N={n}] P4 {n1}+{n2}: {int(solved.sum()-is_loc.sum())}/{int(direct_mask.sum())} rem={int((~solved).sum())} ({time.monotonic()-t0:.1f}s)")
  t_rep = time.monotonic() - t0
  log(f"[N={n}] replay complete ({N} leaves, rem_hint={int((~solved).sum())}) in {t_rep:.2f}s; starting exact int/Fraction audit...")
  t1 = time.monotonic()
  direct_idx = [i for i in range(N) if not is_loc[i]]
  to_rescue = []; worst_d = None
  for c0 in range(0, len(direct_idx), 4096):
    chunk = direct_idx[c0:c0+4096]
    mats_np = np.empty((len(chunk), n, n), dtype=np.float64)
    mats_int = []; meta_c = []
    for bi, li in enumerate(chunk):
      row = float_to_int_row(sol[li], n)
      d = row[:n]; centers = row[n:n+E]; u = row[n+E:2*n+E]
      tau, k, beta = row[2*n+E], row[2*n+E+1], row[2*n+E+2]; r = row[2*n+E+3:]
      req(min(d) > 0 and min(r) >= 0 and k > 0 and beta >= SCALE, 'dual domain')
      sh, s, tr, pen = build_shifted_fast(d, centers, u, tau, n)
      mats_int.append(sh); mats_np[bi] = sh
      meta_c.append((li, d, centers, k, beta, r, s, tr, pen))
    eigs_top3 = np.maximum(np.linalg.eigvalsh(mats_np)[:, -3:][:, ::-1], 0.0).astype(np.int64)
    for bi, (li, d, centers, k, beta, r, s, tr, pen) in enumerate(meta_c):
      hints = (int(eigs_top3[bi, 0]), int(eigs_top3[bi, 1]), int(eigs_top3[bi, 2]))
      top_sq = top3_sq(mats_int[bi], hints, n)
      unit = 2 * 400 * s * s * SCALE
      rb = F(2 * (tr - top_sq), unit * unit) - F(pen, s * SCALE * SCALE)
      lo_m = los[li]; hi_m = his[li]
      costs = 0
      for e_i, (i, j) in enumerate(edges):
        costs += support_exact(lo_m[e_i], hi_m[e_i], k, centers[e_i], beta, r[i] + r[j], d[i] * d[j])
      margin = (F(beta, SCALE) - 1) * T_val - C_val * F(sum(r), SCALE) + F(costs, GRID) + F(k, SCALE) * rb
      if margin <= 0:
        to_rescue.append(li)
      elif worst_d is None or margin < worst_d:
        worst_d = margin
  rescued = len(to_rescue)
  if to_rescue:
    r_idx = np.array(to_rescue, dtype=np.int64)
    v_pol = run_batched_n(lo_arr[r_idx], hi_arr[r_idx], sol[r_idx], n, S_mark, Q_lo, T_f, C_f, 0, 120, 0.0, 0.16, 0.05)
    for bi, li in enumerate(to_rescue):
      row = float_to_int_row(v_pol[bi], n)
      if exact_direct_margin(los[li], his[li], row, n, edges, T_val, C_val) <= 0:
        try:
          rescue_leaf_exact(los[li], his[li], sol[li], n, edges, S_mark, Q_lo, T_val, C_val)
        except ArithmeticError:
          log(f"RESCUE FAILED leaf {li}")
          raise
  worst_l = None
  for li, row in st_loc_rows.items():
    m = exact_localized_margin(los[li], his[li], row, edges, T_val, C_val, P_loc)
    req(m > 0, f'localized leaf {li} failed exact check ({float(m):.3e})')
    if worst_l is None or m < worst_l:
      worst_l = m
  log(f"[N={n}] {len(graphs_dict)} graphs, {N} leaves (dir={len(direct_idx)}, loc={len(st_loc_rows)}, rescued={rescued}): "
    f"replay={t_rep:.2f}s, exact={time.monotonic()-t1:.2f}s, worst_dir={float(worst_d):.2e}"
    + (f", worst_loc={float(worst_l):.2e}" if worst_l is not None else ""))
def main():
  t_all = time.monotonic()
  lo_s, hi_s, P_loc = verify_local_certificate()
  t_p = time.monotonic()
  lines = build_profile()
  prove_diameter_7(lines)
  g7 = enumerate_graphs(7, 6, 5)
  req(len(g7) == 40, 'N=7 graph count')
  log(f"[Stage 2] N=7 diameter & 40-graph inventory verified ({time.monotonic()-t_p:.2f}s)")
  verify_forest(
    7, g7,
    lambda rows, mk: (tuple(1970000 if m else 680000 for m in mk), tuple(4230000 if m else 1970000 for m in mk)),
    lambda key, is_mk: not is_mk,
    N7_PIVS_B85, '', '', '', '',
    1.97, 0.68, T7, C7, None
  )
  t_s = time.monotonic()
  caps = prove_n8_caps(lines)
  req(len(caps) == 98, '98 edge caps')
  g8 = enumerate_graphs(8, 4, 10)
  req(len(g8) == 1134 and RESERVED_HEX in g8, 'N=8 graph inventory')
  log(f"[Stage 3] N=8 structural caps (98) & 1,134-graph inventory verified ({time.monotonic()-t_s:.2f}s)")
  EDGES8 = tuple(combinations(range(8), 2))
  def root8(rows, mk):
    tot_e = sum(r.bit_count() for r in rows) // 2
    lo0 = tuple(1940000 if m else 699000 for m in mk)
    hi0 = []
    for (i, j), m in zip(EDGES8, mk):
      if m:
        a = rows[i] & ~(1 << j); b = rows[j] & ~(1 << i)
        k_ = (a ^ b).bit_count(); d_ = (a & b).bit_count()
        m_ = tot_e - 1 - k_ - 2 * d_
        hi0.append(min(7600000, (caps[(k_, d_, m_)] + 1) * 10000))
      else:
        hi0.append(1940000)
    return lo0, tuple(hi0)
  verify_forest(
    8, g8, root8,
    lambda key, is_mk: False,
    N8_PIVS_B85, N8_WARM_B85, N8_HARD_B85, N8_LOC_IDX_B85, N8_ST_LOC_B85,
    1.94, 0.699, T8, C8, P_loc
  )
  log(f"[ALL STAGES PASSED] Total time = {time.monotonic()-t_all:.2f}s | rational CF+decimal 400-char interval certified!")
  print(json.dumps({"interval": [lo_s, hi_s]}))
if __name__ == '__main__':
  main()

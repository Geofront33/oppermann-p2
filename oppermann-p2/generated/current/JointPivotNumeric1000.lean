import PivotMesh321000
import OppermannP2.Analytic.ScoreSieveDirectedTranscendentals
import Mathlib.Data.Nat.Sqrt

/-! Directed rational prices for the two fixed loss moments. All
transcendental evaluations use the verified range-reduced series. -/

namespace OppermannP2.JointPivotNumeric1000

open Finset Real
open PrefixCrossedMomentsAudit (dyad)
open OppermannP2.ScoreSieveDirectedTranscendentals (rationalCeil expUpper)
open scoped Classical

def anchor : ℚ := 1000*0.6931471803
def scale : ℕ := 10^12
def geometric : ℚ := 3.41422
def dyadicStep : ℚ := 0.7071069
def nearCells : ℕ := 24
def shortCells (mode : Bool) : ℕ := if mode then 24 else 42

def degree (mode : Bool) : ℚ := if mode then 2 else 1
def suffixDegree (mode : Bool) : ℚ := if mode then 2 else 3
def center (mode : Bool) : ℚ := if mode then 43/1200 else 0.05375
def widthQ (k l : ℕ) : ℚ :=
  let slope : ℚ := (1.000456-1)*0.55
  max slope (((k:ℚ)+1-max 0 ((l:ℚ)-2-slope*1000))/1000)
def wideWidth (k : ℕ) : ℚ := ((k:ℚ)+1)/1000
def bottom (mode : Bool) (w : ℚ) : ℚ := center mode-w-0.0005/anchor
def top (mode : Bool) (w : ℚ) : ℚ := center mode+degree mode*w
def longStart (mode : Bool) (k l : ℕ) : ℚ :=
  0.55-0.1075-center mode+min 0 ((k:ℚ)-l-1)/1000

def quotientRate (mode : Bool) (k : ℕ) : ℚ := degree mode*(center mode-wideWidth k)
def independentRatio (mode : Bool) (k : ℕ) (w : ℚ) : ℚ :=
  suffixDegree mode*quotientRate mode k/(0.1075-center mode+w)
def jointRatio (mode : Bool) (k l : ℕ) : ℚ :=
  suffixDegree mode*quotientRate mode k/(1.000456*(quotientRate mode k+1/1000)+((l:ℚ)+1)/1000)

def nearProfileSlot (mode : Bool) (k l : ℕ) : ℕ :=
  ⌊32*min 3 (min (quotientRate mode k/0.0176)
    (max (independentRatio mode k (widthQ k l)) (jointRatio mode k l)))⌋₊
def areaProfileSlot (mode : Bool) (k : ℕ) : ℕ :=
  ⌊32*min 3 (min (quotientRate mode k/0.0176) (independentRatio mode k (wideWidth k)))⌋₊

def rounded (q : ℚ) : ℚ := (rationalCeil scale q:ℚ)/scale

def logReduce (q : ℚ) : ℕ := if q<2 then 0 else if q<4 then 1 else if q<8 then 2 else 3

def upperLog (q : ℚ) : ℚ :=
  rounded (OppermannP2.ScoreSieveDirectedTranscendentals.logUpper q (logReduce q) 14)

def expSteps (q : ℚ) (steps : ℕ) : ℕ := if |q| ≤ (2:ℚ)^steps then steps else ⌈|q|⌉₊

def upperExp (q : ℚ) (steps : ℕ) : ℚ := (expUpper q (expSteps q steps) 10 scale:ℚ)/scale

def upperRoot (q : ℚ) : ℚ := ((Nat.sqrt (rationalCeil (scale*scale) q):ℚ)+1)/scale

def primeError (t : ℚ) : ℚ :=
  rounded (151.3/(4*t^4)+181.56/t^5+upperExp (-t) 6)

def mass (mode : Bool) (w : ℚ) : ℚ :=
  let lo := bottom mode w
  rounded (upperLog (top mode w/lo)+primeError (lo*anchor))

def pair (mode : Bool) (w : ℚ) : ℚ :=
  let lo := bottom mode w
  let a := center mode
  let ν := degree mode
  let E := primeError (lo*anchor)
  let A := upperLog (a/lo)
  let B := upperLog (((ν+1)*a-ν*lo)/lo)
  rounded ((ν+1)/2 * A^2+(B+A+E)*E)

def firstOrdinaryRank (mode : Bool) (hi first : ℚ) : ℕ :=
  let r : ℕ := max 1 ⌈first/hi⌉₊
  if decide (r%2=0) = mode then r else r+1

def firstMarkedRank (mode : Bool) : ℕ := if mode then 1 else 2

def taper (z : ℚ) : ℚ := 1-2.104*z

def squareCoefficient (cut : ℚ) : ℚ :=
  0.5+3*151.3/cut^4+cut*upperExp (-cut) 6

def ordinary (mode : Bool) (W lo hi first : ℚ) : ℚ :=
  let r := firstOrdinaryRank mode hi first
  upperExp W 3 * min W (squareCoefficient (lo*anchor)/(lo*anchor))*W^(r-1)/(r.factorial:ℚ)

def marked (mode : Bool) (W hi first : ℚ) : ℚ :=
  let r := firstMarkedRank mode
  let edge : ℚ := 0.124
  let minMark := max edge (first-r*hi)
  W^r/(r.factorial:ℚ)*taper minMark^2/minMark+
    upperExp W 3 * W^(r+2)/((r+2).factorial:ℚ)*taper edge^2/edge

def norm (mode : Bool) (W lo hi first : ℚ) : ℚ :=
  min 1 (rounded ((0.896*upperRoot (4*ordinary mode W lo hi first)+
    upperRoot (2.004*marked mode W hi first/anchor))/1.644))

def shapeCount (mode : Bool) : ℕ := 2*shortCells mode+26

/-- The representative keeps the upper short width and lower long start.
For area loss at least three, it depends only on the difference of the
two loss coordinates. -/
def shapeCode (mode : Bool) (k l : ℕ) : ℕ :=
  let K := shortCells mode
  if l < 3 then
    if l=0 ∨ 3≤k then k else K+3*(l-1)+k
  else if l≤k+3 then K+6+(k+3-l)
  else 2*K+6+(l-k-4)

def shapePosition (mode : Bool) (code : ℕ) : ℕ×ℕ :=
  let K := shortCells mode
  if code<K then (code,0)
  else if code<K+6 then ((code-K)%3,(code-K)/3+1)
  else if code<2*K+6 then (code-(K+6),3)
  else (0,code-(2*K+6)+4)

private def shapeWords (mode : Bool) : Array (ℕ×ℕ) :=
  if mode then #[
    (1218244056,3575857136), (4984618999,5371321769), (11529235833,7256431995), (21108519120,9397805857), (34009114507,11879108951), (50552492405,14745427724),
    (71100437177,18029166542), (96061633521,21973605431), (125899600620,26303962700), (161142417497,31202677233), (202394548705,36730062298), (250351592613,42960819560),
    (305818737696,49986401358), (369734263942,57919236755), (443200040285,66898439256), (527522108927,97499827691), (624266475673,114054503902), (735209617267,133412794706),
    (862770721302,156235369384), (1009748191624,183399086276), (1179743587471,216127940473), (1377424030249,256187526402), (1609024532200,306242288190), (1883211403245,370544220644),
    (1218244056,3612613998), (4984618999,5420322444), (11529235833,7256431995), (1218244056,3649492134), (4984618999,5469536968), (11529235833,7311740658),
    (77863705,1800071505), (1914858124,4138117078), (6355428439,5929852615), (13635936395,7821313648), (24019995415,9986036048), (37802521135,12560438062),
    (55314540066,15528593512), (76928931925,18921770087), (103067331344,23009891906), (134208449205,27477054258), (170898320088,32527209536), (213762749119,38223387743),
    (263522914115,44644155130), (321014941015,51885780041), (387214942063,60066775427), (463271692978,69334086370), (550550441551,101416735374), (650693698607,118625610372),
    (765544453796,138781658185), (897682283806,162599276827), (1050058955721,191026768536), (1226508460568,225400922776), (1432033669912,267670261304), (1673378296723,320813501309),
    (77863705,1819033741), (77863705,1838051808), (77863705,1857126045), (77863705,1876256796), (77863705,1895444407), (77863705,1914689230),
    (77863705,1933991618), (77863705,1953351930), (77863705,1972770527), (77863705,1992247774), (77863705,2011784042), (77863705,2031379704),
    (77863705,2051035135), (77863705,2070750718), (77863705,2090526838), (77863705,2110363883), (77863705,2130262246), (77863705,2150222325),
    (77863705,2170244519), (77863705,2190329236)]
  else #[
    (354540462,677357188), (1441838554,1366448106), (3304824574,2084896182), (5989570052,2831814306), (9545580800,3611211336), (14026121749,4427486038),
    (19488579704,5285474168), (25994869369,6190502378), (33611888848,7148450230), (42412031913,8165821853), (52473765580,9249829248), (63882283089,10408489835),
    (76730244222,11650741685), (91118617220,12986581262), (107157639360,14427230355), (124967916878,15985341736), (144681689492,17675257271), (166444283585,19510841909),
    (190415828565,21513260578), (216773211382,23702076169), (245712423053,26101003934), (277451326232,28737292429), (312232985430,31642391455), (350329725073,54605908633),
    (392048155828,60860108591), (437735519097,67843782351), (487701819675,75662105520), (542498136302,84439806148), (602582193737,94325909335), (668530787580,105500020864),
    (741010294505,118180856245), (820795888526,132638168532), (908796206207,149180992909), (1006086185743,168253526530), (1113950228388,190376195892), (1233942121176,216238861531),
    (1367969416854,246757164431), (1518417414272,283178067073), (1688340164918,327253451846), (1881772463418,381539712799), (2103906638404,449944233827), (2362776778867,538730098929),
    (354540462,682017615), (1441838554,1375793600), (3304824574,2084896182), (354540462,686697129), (1441838554,1385177702), (3304824574,2099004879),
    (22318252,172041228), (556762049,861963938), (1834451130,1565279646), (3899076729,2284709371), (6797543073,3024070415), (10580266843,3812286840),
    (15301511056,4638550705), (21019758147,5507815522), (27798127770,6425540441), (35704845816,7397754512), (44813772195,8431131065), (55204996312,9533074313),
    (66965510747,10711820958), (80189975615,11976560567), (94981588514,13337579906), (111453077942,14806438549), (129727841929,16396186215), (149941258469,18121636818),
    (172242192078,19996718671), (196794781190,22043829656), (223780467948,24282985130), (253400448914,26738730912), (285878569319,29439301044), (321464817688,32417321124),
    (360439600615,56111061681), (403119061459,62539257633), (449861828324,69721684127), (500976624171,77768040505), (557049222686,86808651669), (618546693409,96999548761),
    (686066738780,108529236132), (760301027439,121627941051), (842055591449,136566966493), (932277447108,153709158292), (1032089354139,173491447911), (1142836911069,196479825132),
    (1266153469924,223413319850), (1404052736442,255278739192), (1559066266372,293429742585), (1734458215220,339784951387), (1934581836789,397174367916), (2165017410509,469980947158),
    (22318252,173220955), (22318252,174405537), (22318252,175595019), (22318252,176789441), (22318252,177988846), (22318252,179193276),
    (22318252,180404002), (22318252,181618616), (22318252,182838387), (22318252,184063362), (22318252,185293586), (22318252,186529106),
    (22318252,187769968), (22318252,189016220), (22318252,190267910), (22318252,191525088), (22318252,192787803), (22318252,194056103),
    (22318252,195330042), (22318252,196609669)]

def pairWord (mode : Bool) (code : ℕ) : ℚ :=
  ((shapeWords mode)[code]!.1:ℚ)/scale

def normWord (mode : Bool) (code : ℕ) : ℚ :=
  ((shapeWords mode)[code]!.2:ℚ)/scale

def shapeOK (mode : Bool) (code : ℕ) : Bool :=
  let (k,l) := shapePosition mode code
  let w := widthQ k l
  decide (pair mode w ≤ pairWord mode code ∧
    norm mode (mass mode w) (bottom mode w) (top mode w) (longStart mode k l) ≤ normWord mode code)

def nearCost (mode : Bool) (k l : ℕ) : ℚ :=
  let code := shapeCode mode k l
  rounded (pairWord mode code * PivotMesh321000.profile (nearProfileSlot mode k l) * normWord mode code)

def areaCost (mode : Bool) (k : ℕ) : ℚ :=
  rounded (pairWord mode k * PivotMesh321000.profile (areaProfileSlot mode k))

def rowWeight (mode : Bool) (k : ℕ) : ℚ :=
  if k < shortCells mode then
    ((∑ l∈range nearCells,nearCost mode k l * dyadicStep^l) +
      areaCost mode k*dyadicStep^nearCells*geometric)*dyadicStep^k
  else 0

def shortTail (mode : Bool) : ℚ := geometric^2*dyadicStep^(shortCells mode)/2

def blockWeight (mode : Bool) (block : ℕ) : ℚ :=
  ∑ offset ∈ range 4,rowWeight mode (4*block+offset)

def blockCount (mode : Bool) : ℕ := if mode then 6 else 11

private def blockWords (mode : Bool) : Array ℕ :=
  if mode then #[
    685356812262, 3184295462187, 5164061279181, 5906212657186, 6726153383424, 8642827758316]
  else #[
    14718401883, 80198872790, 153108325220, 182213352072, 175839716660, 159014558529,
    168421850107, 128525956107, 98606369562, 64301834865, 24981695277]

def blockCap (mode : Bool) (block : ℕ) : ℚ :=
  ((blockWords mode)[block]! : ℚ)/10^16

def momentCap (mode : Bool) : ℚ := if mode then 0.00445387 else 0.00012778

def rationalMoment (mode : Bool) : ℚ :=
  (∑ k∈range (shortCells mode),rowWeight mode k)+shortTail mode

theorem rounded_nonneg (q : ℚ) : 0 ≤ rounded q := by unfold rounded; positivity

end OppermannP2.JointPivotNumeric1000

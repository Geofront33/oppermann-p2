import PivotHarmonicMesh32
import JointPivotNumericSound1000
import OppermannP2.Analytic.ScoreSieveDirectedTranscendentals
import Mathlib.Data.Nat.Sqrt

/-! Directed rational prices for the two fixed loss moments. All
transcendental evaluations use the verified range-reduced series. -/

namespace OppermannP2.JointPivotHarmonicNumeric988

open Finset Real
open PrefixCrossedMomentsAudit (dyad)
open OppermannP2.ScoreSieveDirectedTranscendentals (rationalCeil expUpper)
open scoped Classical

open JointPivotNumeric1000 (scale rounded upperLog upperExp upperRoot primeError squareCoefficient)

def anchor : ℚ := 988*0.6931471803
def geometric : ℚ := 3.41422
def dyadicStep : ℚ := 0.7071069
def nearCells : ℕ := 24
def shortCells (mode : Bool) : ℕ := if mode then 27 else 45

def degree (mode : Bool) : ℚ := if mode then 2 else 1
def suffixDegree (mode : Bool) : ℚ := if mode then 2 else 3
def center (mode : Bool) : ℚ := if mode then 0.036 else 0.054
def widthQ (k l : ℕ) : ℚ :=
  let slope : ℚ := (1.000456-1)*0.55
  max slope (((k:ℚ)+1-max 0 ((l:ℚ)-2-slope*988))/988)
def wideWidth (k : ℕ) : ℚ := ((k:ℚ)+1)/988
def bottom (mode : Bool) (w : ℚ) : ℚ := center mode-w-0.0005/anchor
def top (mode : Bool) (w : ℚ) : ℚ := center mode+degree mode*w
def longStart (mode : Bool) (k l : ℕ) : ℚ :=
  0.442-center mode+min 0 ((k:ℚ)-l-1)/988

def quotientRate (mode : Bool) (k : ℕ) : ℚ := degree mode*(center mode-wideWidth k)
def independentRate (mode : Bool) (w : ℚ) : ℚ :=
  (0.108-center mode+w)/suffixDegree mode
def jointRate (mode : Bool) (k l : ℕ) : ℚ :=
  (1.000456*(quotientRate mode k+1/988)+((l:ℚ)+1)/988)/suffixDegree mode

def nearProfileSlot (mode : Bool) (k l : ℕ) : ℕ :=
  ⌊32*min 3 (min (quotientRate mode k/0.0176)
    (max (quotientRate mode k/independentRate mode (widthQ k l))
      (quotientRate mode k/jointRate mode k l)))⌋₊
def areaProfileSlot (mode : Bool) (k : ℕ) : ℕ :=
  ⌊32*min 3 (quotientRate mode k/max 0.0176 (independentRate mode (wideWidth k)))⌋₊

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
    (1237120345,3644127112), (5062329860,5473167550), (11711247854,7393454128), (21446666049,9574916235), (34562620370,12103292517),
    (51389195104,15025066909), (72298260533,18373861233), (97710369669,22401083624), (128103080672,26823501423), (164021185360,31830075270),
    (206089167859,37483727415), (255026791075,43862556033), (311668660177,51062333275), (376989227802,59201044046), (452135392451,68425048082),
    (538470127628,99945060154), (637632885620,117038406610), (751479488931,137069058151), (882569588754,160746475216), (1033861908096,189016519919),
    (1209191554145,223211819352), (1413565229958,265275626901), (1653735808654,318180151570), (1939207467804,386748038647), (2284128756333,479352777778),
    (2711195340591,611926313881), (3260161872546,818050274361), (1237120345,3681791802), (5062329860,5523385432), (11711247854,7393454128),
    (1237120345,3719582457), (5062329860,5573824907), (11711247854,7450148974), (77270766,1823752944), (1935066388,4211692836),
    (6437015779,6037147955), (13825110823,7962906154), (24369481377,10166909468), (38372615208,12789211974), (56174375401,15813855316),
    (78158001892,19273334295), (104757337688,23446272118), (136465556312,28007469111), (173845939965,33167928881), (217544991378,38993374862),
    (268308924193,45565927294), (327004415704,52986387683), (394645254691,61379118960), (472427285895,70898729253), (561775538074,103936841751),
    (664410104297,121706615075), (782255163366,142564825593), (918043039507,167279654972), (1074895945113,196874933138), (1256900209337,232808134582),
    (1469429665717,277227852205), (1719801517144,333464973071), (2018443645420,407015199421), (2381138348564,507598658113), (2833766190244,654187592269),
    (77270766,1843069770), (77270766,1862444320), (77270766,1881876951), (77270766,1901368023), (77270766,1920917902),
    (77270766,1940526955), (77270766,1960195555), (77270766,1979924080), (77270766,1999712909), (77270766,2019562426),
    (77270766,2039473020), (77270766,2059445085), (77270766,2079479016), (77270766,2099575214), (77270766,2119734086),
    (77270766,2139956039), (77270766,2160241487), (77270766,2180590848), (77270766,2201004545), (77270766,2221483005)]
  else #[
    (359933223,692638468), (1463922466,1397353984), (3355902184,2132311151), (6083047373,2896581002), (9696078398,3694285382),
    (14249599155,4529950358), (19802475064,5408555607), (26418256540,6335591053), (34165654542,7317122076), (43119075936,8359864985),
    (53359227771,9471274875), (64973801207,10659648665), (78058247868,11934247085), (92716663835,13305440803), (109062799593,14784888028),
    (127221218150,16385754028), (147328628537,18122987646), (169535420225,20010896883), (194007481468,22071796022), (220928270080,24326073852),
    (250501309621,26798584702), (282953140302,29517937343), (318536882327,32517214584), (357536595534,56125372931), (400272704764,62591315781),
    (447108885277,69819800506), (498363011966,77922442999), (554623491730,87031985452), (616368161369,97307536178), (684205434682,108941559762),
    (758840108661,122169449131), (841094532848,137283051609), (931935926837,154613428255), (1032513138578,174650896994), (1144205208828,197965419949),
    (1268689694052,225321246456), (1408040101415,257742535361), (1564871459930,296640297827), (1742569178438,344025009892), (1945671851186,402881206785),
    (2180028456393,477867184715), (2455090033579,576616318023), (2784719447541,712784206274), (3192559028538,912550925390), (3722816421278,1000000000000),
    (359933223,697444853), (1463922466,1406992882), (3355902184,2132311151), (359933223,702367946), (1463922466,1416672314),
    (3355902184,2146865112), (22124420,173834575), (562498040,879566222), (1857528604,1598696340), (3951925798,2334585346),
    (6893713592,3090960328), (10734541681,3897632479), (15530033039,4743454804), (21340172619,5633527830), (28229743071,6573477628),
    (36268814348,7569523400), (45533295234,8628555797), (56105556286,9758228244), (68075135387,10967064282), (81539539246,12264584979),
    (96605156756,13661462071), (113388303421,15169704834), (132016420164,16802892099), (152629455217,18576465930), (175381454822,20504775362),
    (200442457154,22611456909), (228000642765,24917359818), (258264942170,27448209437), (291468122590,30233650230), (327870528514,33308003540),
    (367764676335,57661909004), (411480998713,64307390837), (459395172986,71741338563), (511822713623,80080188377), (569390012664,89462670220),
    (632584245213,100055423458), (702036009529,112060533312), (778477046992,125725926700), (862762715391,141342664029), (955901563734,159307394906),
    (1059094170606,180096534140), (1173786329272,204332773975), (1301743162165,232835967069), (1445156342936,266711818158), (1606806088852,307495506459),
    (1790319538428,357395111930), (2000397221140,419726415954), (2243972017020,499738034015), (2530982161221,606146743021), (2877252079536,754900065213),
    (3310101384115,977253099985), (22124420,175036854), (22124420,176244171), (22124420,177456571), (22124420,178674098),
    (22124420,179898004), (22124420,181125920), (22124420,182359100), (22124420,183597590), (22124420,184841436),
    (22124420,186090687), (22124420,187345392), (22124420,188605599), (22124420,189871357), (22124420,191142719),
    (22124420,192419733), (22124420,193702453), (22124420,194990930), (22124420,196285218), (22124420,197585370),
    (22124420,198891441)]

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
  rounded (pairWord mode code * PivotHarmonicMesh32.profile (nearProfileSlot mode k l) * normWord mode code)

def areaCost (mode : Bool) (k : ℕ) : ℚ :=
  rounded (pairWord mode k * PivotHarmonicMesh32.profile (areaProfileSlot mode k))

def rowWeight (mode : Bool) (k : ℕ) : ℚ :=
  if k < shortCells mode then
    ((∑ l∈range nearCells,nearCost mode k l * dyadicStep^l) +
      areaCost mode k*dyadicStep^nearCells*geometric)*dyadicStep^k
  else 0

def shortTail (mode : Bool) : ℚ := geometric^2*dyadicStep^(shortCells mode)/2

def blockWeight (mode : Bool) (block : ℕ) : ℚ :=
  ∑ offset ∈ range 4,rowWeight mode (4*block+offset)

def blockCount (mode : Bool) : ℕ := if mode then 7 else 12

private def blockWords (mode : Bool) : Array ℕ :=
  if mode then #[494242564616, 2305771311974, 3747071084085, 4304308548912, 4937586938132, 6522340178388, 7997831459748]
  else #[10638180371, 57702746011, 109567388343, 132629624729, 128164602677, 116089206410, 123253069085, 96485875709, 73215369365, 48140605192, 37679999973, 8753023587]

def blockCap (mode : Bool) (block : ℕ) : ℚ :=
  ((blockWords mode)[block]! : ℚ)/10^16

def momentCap (mode : Bool) : ℚ := if mode then 35340103/10^10 else 952146/10^10

def rationalMoment (mode : Bool) : ℚ :=
  (∑ k∈range (shortCells mode),rowWeight mode k)+shortTail mode

end OppermannP2.JointPivotHarmonicNumeric988

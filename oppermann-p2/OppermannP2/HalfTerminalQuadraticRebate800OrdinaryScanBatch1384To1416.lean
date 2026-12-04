import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1384
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1416

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1384To1386

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1385

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18195,.truncation 4⟩, ⟨25059,.truncation 2⟩, ⟨25060,.quadratic (2849964456475516)⟩, ⟨25061,.quadratic (2849885644205681)⟩, ⟨25062,.quadratic (2849846452949750)⟩, ⟨25063,.quadratic (2849767824589795)⟩, ⟨25064,.quadratic (2849696405533431)⟩, ⟨25065,.quadratic (2849617951970278)⟩, ⟨25066,.quadratic (2849579645034222)⟩, ⟨25067,.quadratic (2849501377195552)⟩, ⟨25068,.quadratic (2849431343008742)⟩, ⟨25069,.quadratic (2849353249319527)⟩, ⟨25070,.quadratic (2849316207227824)⟩, ⟨25071,.quadratic (2849238125288459)⟩, ⟨25072,.quadratic (2849216299705494)⟩, ⟨25073,.quadratic (2849138122632583)⟩, ⟨25074,.quadratic (2849101151285269)⟩, ⟨25075,.quadratic (2849023162799032)⟩, ⟨25076,.quadratic (2848952002741056)⟩, ⟨25077,.quadratic (2848874186185715)⟩, ⟨25078,.quadratic (2848839069412875)⟩, ⟨25079,.quadratic (2848761443979578)⟩, ⟨25080,.quadratic (2848690654386007)⟩, ⟨25081,.quadratic (2848613199628886)⟩, ⟨25082,.quadratic (2848578388748118)⟩, ⟨25083,.quadratic (2848500950754383)⟩, ⟨25084,.quadratic (2848478520606190)⟩, ⟨25085,.quadratic (2848400983566074)⟩, ⟨25086,.quadratic (2848367216948184)⟩, ⟨25087,.quadratic (2848289874326732)⟩, ⟨25088,.quadratic (2848217952544019)⟩, ⟨25089,.quadratic (2848140778092377)⟩, ⟨25090,.quadratic (2848107909241692)⟩, ⟨25091,.quadratic (2848030931195350)⟩, ⟨25092,.quadratic (2847960405277031)⟩, ⟨25093,.quadratic (2847883595101676)⟩, ⟨25094,.quadratic (2847852011885890)⟩, ⟨25095,.quadratic (2847775222731681)⟩, ⟨25096,.quadratic (2847751160480159)⟩, ⟨25097,.quadratic (2847674268124266)⟩, ⟨25098,.quadratic (2847642759475255)⟩, ⟨25099,.quadratic (2847566065806728)⟩, ⟨25100,.quadratic (2847494403044870)⟩, ⟨25101,.quadratic (2847417875297098)⟩, ⟨25102,.quadratic (2847388246522815)⟩, ⟨25103,.quadratic (2847311919368712)⟩, ⟨25104,.quadratic (2847240628305942)⟩, ⟨25105,.quadratic (2847164466521993)⟩, ⟨25106,.quadratic (2847135154648486)⟩, ⟨25107,.quadratic (2847059017217170)⟩, ⟨25108,.quadratic (2847034341110435)⟩, ⟨25109,.quadratic (2846958098012243)⟩, ⟨25110,.quadratic (2846929838272933)⟩, ⟨25111,.quadratic (2846853797944633)⟩, ⟨25112,.quadratic (2846781362751683)⟩, ⟨25113,.quadratic (2846705485875478)⟩, ⟨25114,.quadratic (2846678138772124)⟩, ⟨25115,.quadratic (2846602466592323)⟩, ⟨25116,.quadratic (2846531437321631)⟩, ⟨25117,.quadratic (2846455928287735)⟩, ⟨25118,.quadratic (2846429883450242)⟩, ⟨25119,.quadratic (2846354401817926)⟩, ⟨25120,.quadratic (2846328070106929)⟩, ⟨25121,.quadratic (2846252479494642)⟩, ⟨25122,.quadratic (2846226511187442)⟩, ⟨25123,.quadratic (2846151127121330)⟩, ⟨25124,.quadratic (2846078948618823)⟩, ⟨25125,.quadratic (2846003726729937)⟩, ⟨25126,.quadratic (2845979659359716)⟩, ⟨25127,.quadratic (2845904646109936)⟩, ⟨25128,.quadratic (2845832840380041)⟩, ⟨25129,.quadratic (2845757988418580)⟩, ⟨25130,.quadratic (2845734257599052)⟩, ⟨25131,.quadratic (2845659435889738)⟩, ⟨25132,.quadratic (2845632479843539)⟩, ⟨25133,.quadratic (2845557546418604)⟩, ⟨25134,.quadratic (2845534870990332)⟩, ⟨25135,.quadratic (2845460148831535)⟩, ⟨25136,.quadratic (2845388641026194)⟩, ⟨25137,.quadratic (2845314079184210)⟩, ⟨25138,.quadratic (2845290873416544)⟩, ⟨25139,.quadratic (2845216523767472)⟩, ⟨25140,.quadratic (2845146435186450)⟩, ⟨25141,.quadratic (2845072245825206)⟩, ⟨25142,.quadratic (2845050369497956)⟩, ⟨25143,.quadratic (2844976214044021)⟩, ⟨25144,.quadratic (2844949044747342)⟩, ⟨25145,.quadratic (2844874775691078)⟩, ⟨25146,.quadratic (2844851514447908)⟩, ⟨25147,.quadratic (2844778918144838)⟩, ⟨25148,.quadratic (2844709132930734)⟩, ⟨25149,.quadratic (2844635238084526)⟩, ⟨25150,.quadratic (2844613892444109)⟩, ⟨25151,.quadratic (2844540214141068)⟩, ⟨25152,.quadratic (2844470807776303)⟩, ⟨25153,.quadratic (2844397288605437)⟩, ⟨25154,.quadratic (2844374829755243)⟩, ⟨25155,.quadratic (2844302809804784)⟩, ⟨25156,.quadratic (2844276478418516)⟩, ⟨25157,.quadratic (2844202881711801)⟩, ⟨25158,.quadratic (2844181492240397)⟩, ⟨25159,.quadratic (2844109575922537)⟩, ⟨25160,.quadratic (2844040477312957)⟩, ⟨25161,.quadratic (2843967258009168)⟩, ⟨25162,.quadratic (2843945342939797)⟩, ⟨25163,.quadratic (2843873805757258)⟩, ⟨25164,.quadratic (2843806141153655)⟩, ⟨25165,.quadratic (2843733300025959)⟩, ⟨25166,.quadratic (2843712727449659)⟩, ⟨25167,.quadratic (2843641388058236)⟩, ⟨25168,.quadratic (2843614848433181)⟩, ⟨25169,.quadratic (2843541930638070)⟩, ⟨25170,.quadratic (2843519960268446)⟩, ⟨25171,.quadratic (2843450201396475)⟩, ⟨25172,.quadratic (2843382849328095)⟩, ⟨25173,.quadratic (2843310310958908)⟩, ⟨25174,.quadratic (2843290278379494)⟩, ⟨25175,.quadratic (2843219435787285)⟩, ⟨25176,.quadratic (2843152468393087)⟩, ⟨25177,.quadratic (2843080310247400)⟩, ⟨25178,.quadratic (2843059152587141)⟩, ⟨25179,.quadratic (2842989990667022)⟩, ⟨25180,.quadratic (2842964303834470)⟩, ⟨25181,.quadratic (2842892069181437)⟩, ⟨30445,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21689,.truncation 3⟩, ⟨27752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18195,.truncation 4⟩, ⟨23875,.truncation 2⟩, ⟨25059,.neighbor⟩, ⟨25181,.truncation 2⟩, ⟨31245,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20578,.truncation 3⟩, ⟨21689,.neighbor⟩, ⟨27364,.truncation 1⟩, ⟨27752,.neighbor⟩, ⟨28552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18195,.truncation 4⟩, ⟨23875,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32045,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20577,.truncation 3⟩, ⟨21689,.neighbor⟩, ⟨27364,.truncation 1⟩, ⟨28552,.neighbor⟩, ⟨28672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18194,.truncation 4⟩, ⟨23875,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32845,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20513,.truncation 3⟩, ⟨21689,.neighbor⟩, ⟨27364,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1385

namespace Stage1386

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18178,.truncation 4⟩, ⟨25047,.truncation 2⟩, ⟨25048,.quadratic (2850623901476567)⟩, ⟨25049,.quadratic (2850544993766784)⟩, ⟨25050,.quadratic (2850504136946302)⟩, ⟨25051,.quadratic (2850425410049834)⟩, ⟨25052,.quadratic (2850355280584804)⟩, ⟨25053,.quadratic (2850276730513559)⟩, ⟨25054,.quadratic (2850236753831585)⟩, ⟨25055,.quadratic (2850158385883723)⟩, ⟨25056,.quadratic (2850089638309543)⟩, ⟨25057,.quadratic (2850011446945324)⟩, ⟨25058,.quadratic (2849972724446105)⟩, ⟨25059,.quadratic (2849894541884279)⟩, ⟨25060,.quadratic (2849874868176256)⟩, ⟨25061,.quadratic (2849796593063714)⟩, ⟨25062,.quadratic (2849757939208052)⟩, ⟨25063,.quadratic (2849679849263458)⟩, ⟨25064,.quadratic (2849609983256991)⟩, ⟨25065,.quadratic (2849532067903451)⟩, ⟨25066,.quadratic (2849495260666797)⟩, ⟨25067,.quadratic (2849417532689333)⟩, ⟨25068,.quadratic (2849348037475810)⟩, ⟨25069,.quadratic (2849270482792270)⟩, ⟨25070,.quadratic (2849233980133552)⟩, ⟨25071,.quadratic (2849156438635419)⟩, ⟨25072,.quadratic (2849136170806961)⟩, ⟨25073,.quadratic (2849058533541106)⟩, ⟨25074,.quadratic (2849023063337832)⟩, ⟨25075,.quadratic (2848945616595779)⟩, ⟨25076,.quadratic (2848874997263206)⟩, ⟨25077,.quadratic (2848797721414120)⟩, ⟨25078,.quadratic (2848763145734888)⟩, ⟨25079,.quadratic (2848686062409558)⟩, ⟨25080,.quadratic (2848616835317841)⟩, ⟨25081,.quadratic (2848539922429072)⟩, ⟨25082,.quadratic (2848506621634460)⟩, ⟨25083,.quadratic (2848429726985099)⟩, ⟨25084,.quadratic (2848407839024126)⟩, ⟨25085,.quadratic (2848330844812045)⟩, ⟨25086,.quadratic (2848297621036438)⟩, ⟨25087,.quadratic (2848220822011391)⟩, ⟨25088,.quadratic (2848150467568942)⟩, ⟨25089,.quadratic (2848073836762224)⟩, ⟨25090,.quadratic (2848042482626015)⟩, ⟨25091,.quadratic (2847966049068986)⟩, ⟨25092,.quadratic (2847896066391546)⟩, ⟨25093,.quadratic (2847819800284465)⟩, ⟨25094,.quadratic (2847788761075110)⟩, ⟨25095,.quadratic (2847712516240500)⟩, ⟨25096,.quadratic (2847690025216615)⟩, ⟨25097,.quadratic (2847613677587413)⟩, ⟨25098,.quadratic (2847583686151002)⟩, ⟨25099,.quadratic (2847507537810247)⟩, ⟨25100,.quadratic (2847436419339002)⟩, ⟨25101,.quadratic (2847360436870380)⟩, ⟨25102,.quadratic (2847331352983488)⟩, ⟨25103,.quadratic (2847255571424249)⟩, ⟨25104,.quadratic (2847185855708264)⟩, ⟨25105,.quadratic (2847110239540475)⟩, ⟨25106,.quadratic (2847082445859846)⟩, ⟨25107,.quadratic (2847006854955374)⟩, ⟨25108,.quadratic (2846982724055177)⟩, ⟨25109,.quadratic (2846907027092189)⟩, ⟨25110,.quadratic (2846879313591154)⟩, ⟨25111,.quadratic (2846803819918867)⟩, ⟨25112,.quadratic (2846732964424111)⟩, ⟨25113,.quadratic (2846657634662436)⟩, ⟨25114,.quadratic (2846631810142657)⟩, ⟨25115,.quadratic (2846556685875980)⟩, ⟨25116,.quadratic (2846486203388293)⟩, ⟨25117,.quadratic (2846411242419785)⟩, ⟨25118,.quadratic (2846385745530601)⟩, ⟨25119,.quadratic (2846310812335486)⟩, ⟨25120,.quadratic (2846286065201353)⟩, ⟨25121,.quadratic (2846211023674962)⟩, ⟨25122,.quadratic (2846186585956410)⟩, ⟨25123,.quadratic (2846111751661084)⟩, ⟨25124,.quadratic (2846040121880224)⟩, ⟨25125,.quadratic (2845965449576572)⟩, ⟨25126,.quadratic (2845941931644598)⟩, ⟨25127,.quadratic (2845867468807097)⟩, ⟨25128,.quadratic (2845797252882155)⟩, ⟨25129,.quadratic (2845722951401952)⟩, ⟨25130,.quadratic (2845700751999083)⟩, ⟨25131,.quadratic (2845626481949387)⟩, ⟨25132,.quadratic (2845600076929989)⟩, ⟨25133,.quadratic (2845525695384851)⟩, ⟨25134,.quadratic (2845503571622211)⟩, ⟨25135,.quadratic (2845429401685079)⟩, ⟨25136,.quadratic (2845359488561603)⟩, ⟨25137,.quadratic (2845285479772612)⟩, ⟨25138,.quadratic (2845263811436191)⟩, ⟨25139,.quadratic (2845190015577878)⟩, ⟨25140,.quadratic (2845120479721742)⟩, ⟨25141,.quadratic (2845046844531084)⟩, ⟨25142,.quadratic (2845025521990135)⟩, ⟨25143,.quadratic (2844951921278531)⟩, ⟨25144,.quadratic (2844926351632849)⟩, ⟨25145,.quadratic (2844852638133536)⟩, ⟨25146,.quadratic (2844830919058224)⟩, ⟨25147,.quadratic (2844758879567008)⟩, ⟨25148,.quadratic (2844689649765617)⟩, ⟨25149,.quadratic (2844616312248136)⟩, ⟨25150,.quadratic (2844595523399404)⟩, ⟨25151,.quadratic (2844522402723959)⟩, ⟨25152,.quadratic (2844454601364138)⟩, ⟨25153,.quadratic (2844381640853147)⟩, ⟨25154,.quadratic (2844360735530278)⟩, ⟨25155,.quadratic (2844289274604500)⟩, ⟨25156,.quadratic (2844263500357035)⟩, ⟨25157,.quadratic (2844190463246951)⟩, ⟨25158,.quadratic (2844169632370723)⟩, ⟨25159,.quadratic (2844098275271362)⟩, ⟨25160,.quadratic (2844030785811223)⟩, ⟨25161,.quadratic (2843958126787321)⟩, ⟨25162,.quadratic (2843937764539694)⟩, ⟨25163,.quadratic (2843866787579499)⟩, ⟨25164,.quadratic (2843799681447083)⟩, ⟨25165,.quadratic (2843727401313743)⟩, ⟨25166,.quadratic (2843707388134594)⟩, ⟨25167,.quadratic (2843636609585110)⟩, ⟨25168,.quadratic (2843611683590612)⟩, ⟨25169,.quadratic (2843539327585598)⟩, ⟨25170,.quadratic (2843518918030698)⟩, ⟨25171,.quadratic (2843449721203280)⟩, ⟨30441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21676,.truncation 3⟩, ⟨27744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18177,.truncation 4⟩, ⟨23863,.truncation 2⟩, ⟨25047,.neighbor⟩, ⟨25172,.truncation 2⟩, ⟨31241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20562,.truncation 3⟩, ⟨21676,.neighbor⟩, ⟨27356,.truncation 1⟩, ⟨27744,.neighbor⟩, ⟨28544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18177,.truncation 4⟩, ⟨23863,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20561,.truncation 3⟩, ⟨21676,.neighbor⟩, ⟨27356,.truncation 1⟩, ⟨28544,.neighbor⟩, ⟨28666,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18176,.truncation 4⟩, ⟨23863,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20497,.truncation 3⟩, ⟨21676,.neighbor⟩, ⟨27356,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1386

private def plans : List Plan := [⟨Stage1385.overrides,Stage1385.pieces⟩, ⟨Stage1386.overrides,Stage1386.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1386 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3493 (ordinaryHeadBands% 3493,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1384 Rebate800OrdinaryBoundary1384.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1384<headSlot k) (high : headSlot k≤1386) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1385 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1386 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1385=3493 by decide +kernel] at lower
  rw [show firstHeadScore 1386=3497 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3493≤k := lower.trans starts
  have beforeEnd : k<3505 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1384 1386
    Rebate800OrdinaryBoundary1384.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1384To1386

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1386To1388

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1387

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18161,.truncation 4⟩, ⟨25035,.truncation 2⟩, ⟨25036,.quadratic (2851282478043757)⟩, ⟨25037,.quadratic (2851203475199262)⟩, ⟨25038,.quadratic (2851160963408437)⟩, ⟨25039,.quadratic (2851082138435260)⟩, ⟨25040,.quadratic (2851013288642584)⟩, ⟨25041,.quadratic (2850934642269273)⟩, ⟨25042,.quadratic (2850893006349279)⟩, ⟨25043,.quadratic (2850814539261988)⟩, ⟨25044,.quadratic (2850747068020780)⟩, ⟨25045,.quadratic (2850668779412399)⟩, ⟨25046,.quadratic (2850628389650987)⟩, ⟨25047,.quadratic (2850550107294490)⟩, ⟨25048,.quadratic (2850532573053237)⟩, ⟨25049,.quadratic (2850454201220918)⟩, ⟨25050,.quadratic (2850413880248797)⟩, ⟨25051,.quadratic (2850335690045377)⟩, ⟨25052,.quadratic (2850267108130590)⟩, ⟨25053,.quadratic (2850189094535798)⟩, ⟨25054,.quadratic (2850150608276483)⟩, ⟨25055,.quadratic (2850072778491039)⟩, ⟨25056,.quadratic (2850004568267367)⟩, ⟨25057,.quadratic (2849926914382858)⟩, ⟨25058,.quadratic (2849888729648456)⟩, ⟨25059,.quadratic (2849811085808667)⟩, ⟨25060,.quadratic (2849792964173851)⟩, ⟨25061,.quadratic (2849715227512356)⟩, ⟨25062,.quadratic (2849678072542903)⟩, ⟨25063,.quadratic (2849600522735022)⟩, ⟨25064,.quadratic (2849531195937753)⟩, ⟨25065,.quadratic (2849453819763283)⟩, ⟨25066,.quadratic (2849417552028736)⟩, ⟨25067,.quadratic (2849340364670846)⟩, ⟨25068,.quadratic (2849272426406611)⟩, ⟨25069,.quadratic (2849195411843500)⟩, ⟨25070,.quadratic (2849160409429177)⟩, ⟨25071,.quadratic (2849083409839521)⟩, ⟨25072,.quadratic (2849063682825197)⟩, ⟨25073,.quadratic (2848986586484193)⟩, ⟨25074,.quadratic (2848951657652922)⟩, ⟨25075,.quadratic (2848874753164758)⟩, ⟨25076,.quadratic (2848805695397140)⟩, ⟨25077,.quadratic (2848728961778044)⟩, ⟨25078,.quadratic (2848695895405100)⟩, ⟨25079,.quadratic (2848619355402803)⟩, ⟨25080,.quadratic (2848550670566682)⟩, ⟨25081,.quadratic (2848474300582639)⟩, ⟨25082,.quadratic (2848441542593236)⟩, ⟨25083,.quadratic (2848365191302223)⟩, ⟨25084,.quadratic (2848344869131857)⟩, ⟨25085,.quadratic (2848268418297039)⟩, ⟨25086,.quadratic (2848236707874679)⟩, ⟨25087,.quadratic (2848160453057565)⟩, ⟨25088,.quadratic (2848090641638025)⟩, ⟨25089,.quadratic (2848014554816385)⟩, ⟨25090,.quadratic (2847983744480529)⟩, ⟨25091,.quadratic (2847907855041062)⟩, ⟨25092,.quadratic (2847839442284073)⟩, ⟨25093,.quadratic (2847763720750012)⟩, ⟨25094,.quadratic (2847734197461673)⟩, ⟨25095,.quadratic (2847658497904594)⟩, ⟨25096,.quadratic (2847636550956553)⟩, ⟨25097,.quadratic (2847560748278210)⟩, ⟨25098,.quadratic (2847531301616112)⟩, ⟨25099,.quadratic (2847455698714114)⟩, ⟨25100,.quadratic (2847386154267788)⟩, ⟨25101,.quadratic (2847310717233473)⟩, ⟨25102,.quadratic (2847283150452846)⟩, ⟨25103,.quadratic (2847207915308952)⟩, ⟨25104,.quadratic (2847138744874558)⟩, ⟨25105,.quadratic (2847063675030061)⟩, ⟨25106,.quadratic (2847036427883903)⟩, ⟨25107,.quadratic (2846961383860414)⟩, ⟨25108,.quadratic (2846938831704151)⟩, ⟨25109,.quadratic (2846863682172813)⟩, ⟨25110,.quadratic (2846837490259363)⟩, ⟨25111,.quadratic (2846762544708253)⟩, ⟨25112,.quadratic (2846692236358149)⟩, ⟨25113,.quadratic (2846617454978886)⟩, ⟨25114,.quadratic (2846592178539364)⟩, ⟨25115,.quadratic (2846517602960621)⟩, ⟨25116,.quadratic (2846448704195872)⟩, ⟨25117,.quadratic (2846374292315364)⟩, ⟨25118,.quadratic (2846350324967022)⟩, ⟨25119,.quadratic (2846275941946091)⟩, ⟨25120,.quadratic (2846251743947913)⟩, ⟨25121,.quadratic (2846177252207776)⟩, ⟨25122,.quadratic (2846153364151942)⟩, ⟨25123,.quadratic (2846079080550909)⟩, ⟨25124,.quadratic (2846009039872716)⟩, ⟨25125,.quadratic (2845934918633493)⟩, ⟨25126,.quadratic (2845912931563407)⟩, ⟨25127,.quadratic (2845839020545158)⟩, ⟨25128,.quadratic (2845769355817956)⟩, ⟨25129,.quadratic (2845695606667444)⟩, ⟨25130,.quadratic (2845673959204369)⟩, ⟨25131,.quadratic (2845600241552635)⟩, ⟨25132,.quadratic (2845575430262032)⟩, ⟨25133,.quadratic (2845501602145102)⟩, ⟨25134,.quadratic (2845481014993705)⟩, ⟨25135,.quadratic (2845407399454131)⟩, ⟨25136,.quadratic (2845338039705568)⟩, ⟨25137,.quadratic (2845264585751909)⟩, ⟨25138,.quadratic (2845243471911805)⟩, ⟨25139,.quadratic (2845170231699938)⟩, ⟨25140,.quadratic (2845102294898272)⟩, ⟨25141,.quadratic (2845029216212085)⟩, ⟨25142,.quadratic (2845009435747505)⟩, ⟨25143,.quadratic (2844936392239917)⟩, ⟨25144,.quadratic (2844911378226631)⟩, ⟨25145,.quadratic (2844838222761217)⟩, ⟨25146,.quadratic (2844817060989413)⟩, ⟨25147,.quadratic (2844745579364383)⟩, ⟨25148,.quadratic (2844677953447665)⟩, ⟨25149,.quadratic (2844605174764637)⟩, ⟨25150,.quadratic (2844585938069952)⟩, ⟨25151,.quadratic (2844513376307782)⟩, ⟨25152,.quadratic (2844446131996577)⟩, ⟨25153,.quadratic (2844373730908819)⟩, ⟨25154,.quadratic (2844353383877652)⟩, ⟨25155,.quadratic (2844282482120625)⟩, ⟨25156,.quadratic (2844258315740431)⟩, ⟨25157,.quadratic (2844185838860276)⟩, ⟨25158,.quadratic (2844166559513107)⟩, ⟨25159,.quadratic (2844095762773606)⟩, ⟨25160,.quadratic (2844028831840006)⟩, ⟨25161,.quadratic (2843956733980368)⟩, ⟨25162,.quadratic (2843936931114351)⟩, ⟨25163,.quadratic (2843866515019412)⟩, ⟨30437,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21662,.truncation 3⟩, ⟨27736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18161,.truncation 4⟩, ⟨23852,.truncation 2⟩, ⟨25035,.neighbor⟩, ⟨25163,.truncation 2⟩, ⟨31237,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20547,.truncation 3⟩, ⟨20549,.neighbor⟩, ⟨20551,.truncation 3⟩, ⟨21662,.neighbor⟩, ⟨27348,.truncation 1⟩, ⟨27736,.neighbor⟩, ⟨28536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18160,.truncation 4⟩, ⟨23852,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32037,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20545,.truncation 3⟩, ⟨21662,.neighbor⟩, ⟨27348,.truncation 1⟩, ⟨28536,.neighbor⟩, ⟨28661,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18159,.truncation 4⟩, ⟨23852,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32837,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20481,.truncation 3⟩, ⟨21662,.neighbor⟩, ⟨27348,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1387

namespace Stage1388

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18143,.truncation 4⟩, ⟨25023,.truncation 2⟩, ⟨25024,.quadratic (2851940190898532)⟩, ⟨25025,.quadratic (2851861093709558)⟩, ⟨25026,.quadratic (2851816937304924)⟩, ⟨25027,.quadratic (2851738015248187)⟩, ⟨25028,.quadratic (2851670434799284)⟩, ⟨25029,.quadratic (2851591693205270)⟩, ⟨25030,.quadratic (2851548407877287)⟩, ⟨25031,.quadratic (2851469842291478)⟩, ⟨25032,.quadratic (2851403637103292)⟩, ⟨25033,.quadratic (2851325252058393)⟩, ⟨25034,.quadratic (2851283205978235)⟩, ⟨25035,.quadratic (2851204824749890)⟩, ⟨25036,.quadratic (2851189416646548)⟩, ⟨25037,.quadratic (2851110948470403)⟩, ⟨25038,.quadratic (2851068971250774)⟩, ⟨25039,.quadratic (2850990681411900)⟩, ⟨25040,.quadratic (2850923373865475)⟩, ⟨25041,.quadratic (2850845262591622)⟩, ⟨25042,.quadratic (2850805112769089)⟩, ⟨25043,.quadratic (2850727182054165)⟩, ⟨25044,.quadratic (2850660246455142)⟩, ⟨25045,.quadratic (2850582493650834)⟩, ⟨25046,.quadratic (2850542639858595)⟩, ⟨25047,.quadratic (2850464894547206)⟩, ⟨25048,.quadratic (2850448907036240)⟩, ⟨25049,.quadratic (2850371072002289)⟩, ⟨25050,.quadratic (2850332240727338)⟩, ⟨25051,.quadratic (2850254588991857)⟩, ⟨25052,.quadratic (2850186544611077)⟩, ⟨25053,.quadratic (2850109068736855)⟩, ⟨25054,.quadratic (2850071120527718)⟩, ⟨25055,.quadratic (2849993829739804)⟩, ⟨25056,.quadratic (2849927170666974)⟩, ⟨25057,.quadratic (2849850055406523)⟩, ⟨25058,.quadratic (2849813368530639)⟩, ⟨25059,.quadratic (2849736265005081)⟩, ⟨25060,.quadratic (2849718682937401)⟩, ⟨25061,.quadratic (2849641485767660)⟩, ⟨25062,.quadratic (2849604870499266)⟩, ⟨25063,.quadratic (2849527861475491)⟩, ⟨25064,.quadratic (2849460090554485)⟩, ⟨25065,.quadratic (2849383254718449)⟩, ⟨25066,.quadratic (2849348486409764)⟩, ⟨25067,.quadratic (2849271841105424)⟩, ⟨25068,.quadratic (2849204443885652)⟩, ⟨25069,.quadratic (2849127970608688)⟩, ⟨25070,.quadratic (2849093509892837)⟩, ⟨25071,.quadratic (2849017052536258)⟩, ⟨25072,.quadratic (2848998885989870)⟩, ⟨25073,.quadratic (2848922331955123)⟩, ⟨25074,.quadratic (2848888911288320)⟩, ⟨25075,.quadratic (2848812549885213)⟩, ⟨25076,.quadratic (2848744033995802)⟩, ⟨25077,.quadratic (2848667843014511)⟩, ⟨25078,.quadratic (2848635319196855)⟩, ⟨25079,.quadratic (2848559322272780)⟩, ⟨25080,.quadratic (2848492201841258)⟩, ⟨25081,.quadratic (2848416375151651)⟩, ⟨25082,.quadratic (2848385129201964)⟩, ⟨25083,.quadratic (2848309321916746)⟩, ⟨25084,.quadratic (2848289542637405)⟩, ⟨25085,.quadratic (2848213635634372)⟩, ⟨25086,.quadratic (2848182468833619)⟩, ⟨25087,.quadratic (2848106758084673)⟩, ⟨25088,.quadratic (2848038515199112)⟩, ⟨25089,.quadratic (2847962972623038)⟩, ⟨25090,.quadratic (2847933676985557)⟩, ⟨25091,.quadratic (2847858332667422)⟩, ⟨25092,.quadratic (2847790463843336)⟩, ⟨25093,.quadratic (2847715287078828)⟩, ⟨25094,.quadratic (2847686308590597)⟩, ⟨25095,.quadratic (2847611154361653)⟩, ⟨25096,.quadratic (2847590780337661)⟩, ⟨25097,.quadratic (2847515523281498)⟩, ⟨25098,.quadratic (2847487592911629)⟩, ⟨25099,.quadratic (2847412536649094)⟩, ⟨25100,.quadratic (2847343537711755)⟩, ⟨25101,.quadratic (2847268647317291)⟩, ⟨25102,.quadratic (2847241627190129)⟩, ⟨25103,.quadratic (2847166939135179)⟩, ⟨25104,.quadratic (2847099346626166)⟩, ⟨25105,.quadratic (2847024824529650)⟩, ⟨25106,.quadratic (2846999097990025)⟩, ⟨25107,.quadratic (2846924602337599)⟩, ⟨25108,.quadratic (2846902597656856)⟩, ⟨25109,.quadratic (2846827996509944)⟩, ⟨25110,.quadratic (2846802352751457)⟩, ⟨25111,.quadratic (2846727956291299)⟩, ⟨25112,.quadratic (2846659230894670)⟩, ⟨25113,.quadratic (2846584998804043)⟩, ⟨25114,.quadratic (2846561251009281)⟩, ⟨25115,.quadratic (2846487225885571)⟩, ⟨25116,.quadratic (2846418876742659)⟩, ⟨25117,.quadratic (2846345015230350)⟩, ⟨25118,.quadratic (2846321598110652)⟩, ⟨25119,.quadratic (2846247765943661)⟩, ⟨25120,.quadratic (2846225156032134)⟩, ⟨25121,.quadratic (2846151215805416)⟩, ⟨25122,.quadratic (2846128857765649)⟩, ⟨25123,.quadratic (2846055126159515)⟩, ⟨25124,.quadratic (2845985636918105)⟩, ⟨25125,.quadratic (2845912068383063)⟩, ⟨25126,.quadratic (2845890633558426)⟩, ⟨25127,.quadratic (2845817275544630)⟩, ⟨25128,.quadratic (2845749204005104)⟩, ⟨25129,.quadratic (2845676008946281)⟩, ⟨25130,.quadratic (2845655897679621)⟩, ⟨25131,.quadratic (2845582735327167)⟩, ⟨25132,.quadratic (2845558478009188)⟩, ⟨25133,.quadratic (2845485205673098)⟩, ⟨25134,.quadratic (2845465174052954)⟩, ⟨25135,.quadratic (2845392114551440)⟩, ⟨25136,.quadratic (2845324352883626)⟩, ⟨25137,.quadratic (2845251456138055)⟩, ⟨25138,.quadratic (2845231883758509)⟩, ⟨25139,.quadratic (2845159200988569)⟩, ⟨25140,.quadratic (2845091819898109)⟩, ⟨25141,.quadratic (2845019299419834)⟩, ⟨25142,.quadratic (2845000076024356)⟩, ⟨25143,.quadratic (2844927590272141)⟩, ⟨25144,.quadratic (2844904178857119)⟩, ⟨25145,.quadratic (2844831582053233)⟩, ⟨25146,.quadratic (2844811970997174)⟩, ⟨25147,.quadratic (2844741048235620)⟩, ⟨25148,.quadratic (2844673979287972)⟩, ⟨25149,.quadratic (2844601759978691)⟩, ⟨25150,.quadratic (2844583081419940)⟩, ⟨25151,.quadratic (2844511078964136)⟩, ⟨25152,.quadratic (2844445441376082)⟩, ⟨25153,.quadratic (2844373600687950)⟩, ⟨30433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21648,.truncation 3⟩, ⟨27728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18143,.truncation 4⟩, ⟨23840,.truncation 2⟩, ⟨25023,.neighbor⟩, ⟨25153,.truncation 2⟩, ⟨31233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20530,.truncation 3⟩, ⟨20531,.neighbor⟩, ⟨20534,.truncation 3⟩, ⟨21648,.neighbor⟩, ⟨27341,.truncation 1⟩, ⟨27728,.neighbor⟩, ⟨28528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18142,.truncation 4⟩, ⟨23840,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20529,.truncation 3⟩, ⟨21648,.neighbor⟩, ⟨27341,.truncation 1⟩, ⟨28528,.neighbor⟩, ⟨28656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18141,.truncation 4⟩, ⟨23840,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20465,.truncation 3⟩, ⟨21648,.neighbor⟩, ⟨27341,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1388

private def plans : List Plan := [⟨Stage1387.overrides,Stage1387.pieces⟩, ⟨Stage1388.overrides,Stage1388.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1388 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3501 (ordinaryHeadBands% 3501,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1386 Rebate800OrdinaryScanReads1384To1386.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1386<headSlot k) (high : headSlot k≤1388) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1387 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1388 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1387=3501 by decide +kernel] at lower
  rw [show firstHeadScore 1388=3505 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3501≤k := lower.trans starts
  have beforeEnd : k<3513 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1386 1388
    Rebate800OrdinaryScanReads1384To1386.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1386To1388

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1388To1390

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1389

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18125,.truncation 4⟩, ⟨25011,.truncation 2⟩, ⟨25012,.quadratic (2852597043550207)⟩, ⟨25013,.quadratic (2852517852359579)⟩, ⟨25014,.quadratic (2852472063184372)⟩, ⟨25015,.quadratic (2852393044600327)⟩, ⟨25016,.quadratic (2852326723314818)⟩, ⟨25017,.quadratic (2852247886512624)⟩, ⟨25018,.quadratic (2852202963562923)⟩, ⟨25019,.quadratic (2852124300337093)⟩, ⟨25020,.quadratic (2852059350865917)⟩, ⟨25021,.quadratic (2851980869752043)⟩, ⟨25022,.quadratic (2851937178334673)⟩, ⟨25023,.quadratic (2851858699099768)⟩, ⟨25024,.quadratic (2851845402838018)⟩, ⟨25025,.quadratic (2851766839102739)⟩, ⟨25026,.quadratic (2851723216100549)⟩, ⟨25027,.quadratic (2851644827827633)⟩, ⟨25028,.quadratic (2851578784350581)⟩, ⟨25029,.quadratic (2851500576646444)⟩, ⟨25030,.quadratic (2851458773912166)⟩, ⟨25031,.quadratic (2851380743148845)⟩, ⟨25032,.quadratic (2851315072116937)⟩, ⟨25033,.quadratic (2851237221507750)⟩, ⟨25034,.quadratic (2851195709853378)⟩, ⟨25035,.quadratic (2851117863883714)⟩, ⟨25036,.quadratic (2851103996950285)⟩, ⟨25037,.quadratic (2851026063800622)⟩, ⟨25038,.quadratic (2850985571714239)⟩, ⟨25039,.quadratic (2850907818598685)⟩, ⟨25040,.quadratic (2850841047028951)⟩, ⟨25041,.quadratic (2850763471880579)⟩, ⟨25042,.quadratic (2850723858390439)⟩, ⟨25043,.quadratic (2850646465025978)⟩, ⟨25044,.quadratic (2850581075187855)⟩, ⟨25045,.quadratic (2850503859422152)⟩, ⟨25046,.quadratic (2850465494524951)⟩, ⟨25047,.quadratic (2850388287955969)⟩, ⟨25048,.quadratic (2850372838214364)⟩, ⟨25049,.quadratic (2850295541073810)⟩, ⟨25050,.quadratic (2850257247917914)⟩, ⟨25051,.quadratic (2850180135357612)⟩, ⟨25052,.quadratic (2850113641329521)⟩, ⟨25053,.quadratic (2850036704391270)⟩, ⟨25054,.quadratic (2850000253145152)⟩, ⟨25055,.quadratic (2849923502835309)⟩, ⟨25056,.quadratic (2849857383417648)⟩, ⟨25057,.quadratic (2849780807866417)⟩, ⟨25058,.quadratic (2849744660968828)⟩, ⟨25059,.quadratic (2849668098372661)⟩, ⟨25060,.quadratic (2849652071252398)⟩, ⟨25061,.quadratic (2849575414781640)⟩, ⟨25062,.quadratic (2849540298171124)⟩, ⟨25063,.quadratic (2849463831179602)⟩, ⟨25064,.quadratic (2849396601370643)⟩, ⟨25065,.quadratic (2849320306896997)⟩, ⟨25066,.quadratic (2849286080249336)⟩, ⟨25067,.quadratic (2849209976941110)⟩, ⟨25068,.quadratic (2849144138650268)⟩, ⟨25069,.quadratic (2849068207413218)⟩, ⟨25070,.quadratic (2849035253510441)⟩, ⟨25071,.quadratic (2848959338959063)⟩, ⟨25072,.quadratic (2848941714074332)⟩, ⟨25073,.quadratic (2848865702594985)⟩, ⟨25074,.quadratic (2848832824278543)⟩, ⟨25075,.quadratic (2848757005752580)⟩, ⟨25076,.quadratic (2848690052970115)⟩, ⟨25077,.quadratic (2848614405130290)⟩, ⟨25078,.quadratic (2848583392068657)⟩, ⟨25079,.quadratic (2848507939100579)⟩, ⟨25080,.quadratic (2848441361346477)⟩, ⟨25081,.quadratic (2848366078162074)⟩, ⟨25082,.quadratic (2848335375721488)⟩, ⟨25083,.quadratic (2848260112349169)⟩, ⟨25084,.quadratic (2848241900291706)⟩, ⟨25085,.quadratic (2848166537353520)⟩, ⟨25086,.quadratic (2848136884169634)⟩, ⟨25087,.quadratic (2848061718431397)⟩, ⟨25088,.quadratic (2847994019553655)⟩, ⟨25089,.quadratic (2847919021934754)⟩, ⟨25090,.quadratic (2847890271392630)⟩, ⟨25091,.quadratic (2847815472626868)⟩, ⟨25092,.quadratic (2847749175780568)⟩, ⟨25093,.quadratic (2847674544954139)⟩, ⟨25094,.quadratic (2847647081769588)⟩, ⟨25095,.quadratic (2847572474387078)⟩, ⟨25096,.quadratic (2847552646232213)⟩, ⟨25097,.quadratic (2847477936131719)⟩, ⟨25098,.quadratic (2847450552546951)⟩, ⟨25099,.quadratic (2847376043623222)⟩, ⟨25100,.quadratic (2847308621764582)⟩, ⟨25101,.quadratic (2847234279119946)⟩, ⟨25102,.quadratic (2847208778563463)⟩, ⟨25103,.quadratic (2847134639281342)⟩, ⟨25104,.quadratic (2847067594660422)⟩, ⟨25105,.quadratic (2846993621148824)⟩, ⟨25106,.quadratic (2846968442987962)⟩, ⟨25107,.quadratic (2846894496707141)⟩, ⟨25108,.quadratic (2846874074284418)⟩, ⟨25109,.quadratic (2846800023006643)⟩, ⟨25110,.quadratic (2846775907339964)⟩, ⟨25111,.quadratic (2846702061493672)⟩, ⟨25112,.quadratic (2846633885888924)⟩, ⟨25113,.quadratic (2846560204614451)⟩, ⟨25114,.quadratic (2846537007321071)⟩, ⟨25115,.quadratic (2846463533226943)⟩, ⟨25116,.quadratic (2846396771225605)⟩, ⟨25117,.quadratic (2846323461600591)⟩, ⟨25118,.quadratic (2846301573685455)⟩, ⟨25119,.quadratic (2846228294118421)⟩, ⟨25120,.quadratic (2846206236290984)⟩, ⟨25121,.quadratic (2846132849430648)⟩, ⟨25122,.quadratic (2846111044343612)⟩, ⟨25123,.quadratic (2846037866642463)⟩, ⟨25124,.quadratic (2845969969997924)⟩, ⟨25125,.quadratic (2845896956498099)⟩, ⟨25126,.quadratic (2845877057781799)⟩, ⟨25127,.quadratic (2845804255457418)⟩, ⟨25128,.quadratic (2845736738109160)⟩, ⟨25129,.quadratic (2845664099533133)⟩, ⟨25130,.quadratic (2845644544306533)⟩, ⟨25131,.quadratic (2845571938230221)⟩, ⟨25132,.quadratic (2845549277881575)⟩, ⟨25133,.quadratic (2845476562927252)⟩, ⟨25134,.quadratic (2845458071410101)⟩, ⟨25135,.quadratic (2845385569239458)⟩, ⟨25136,.quadratic (2845318363193061)⟩, ⟨25137,.quadratic (2845246024482794)⟩, ⟨25138,.quadratic (2845227008870670)⟩, ⟨25139,.quadratic (2845154883807227)⟩, ⟨25140,.quadratic (2845089104042142)⟩, ⟨25141,.quadratic (2845017142176271)⟩, ⟨25142,.quadratic (2844999468208164)⟩, ⟨25143,.quadratic (2844927541456288)⟩, ⟨30429,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21636,.truncation 3⟩, ⟨27720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18124,.truncation 4⟩, ⟨23828,.truncation 2⟩, ⟨25011,.neighbor⟩, ⟨25143,.truncation 2⟩, ⟨31229,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20516,.truncation 3⟩, ⟨20518,.neighbor⟩, ⟨20519,.truncation 3⟩, ⟨20521,.neighbor⟩, ⟨20522,.truncation 3⟩, ⟨20524,.neighbor⟩, ⟨20526,.truncation 3⟩, ⟨20527,.neighbor⟩, ⟨20528,.truncation 3⟩, ⟨21636,.neighbor⟩, ⟨27333,.truncation 1⟩, ⟨27720,.neighbor⟩, ⟨28520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18124,.truncation 4⟩, ⟨23828,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32029,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20513,.truncation 3⟩, ⟨21636,.neighbor⟩, ⟨27333,.truncation 1⟩, ⟨28520,.neighbor⟩, ⟨28650,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18123,.truncation 4⟩, ⟨23828,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32829,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20450,.truncation 3⟩, ⟨21636,.neighbor⟩, ⟨27333,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1389

namespace Stage1390

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18109,.truncation 4⟩, ⟨24999,.truncation 2⟩, ⟨25000,.quadratic (2853253028479049)⟩, ⟨25001,.quadratic (2853173744308929)⟩, ⟨25002,.quadratic (2853126336158020)⟩, ⟨25003,.quadratic (2853047222986484)⟩, ⟨25004,.quadratic (2852982151563326)⟩, ⟨25005,.quadratic (2852903220520289)⟩, ⟨25006,.quadratic (2852856672512783)⟩, ⟨25007,.quadratic (2852777913126674)⟩, ⟨25008,.quadratic (2852714210453719)⟩, ⟨25009,.quadratic (2852635633937930)⟩, ⟨25010,.quadratic (2852590312057090)⟩, ⟨25011,.quadratic (2852511735624726)⟩, ⟨25012,.quadratic (2852500536845981)⟩, ⟨25013,.quadratic (2852421877827633)⟩, ⟨25014,.quadratic (2852376620832835)⟩, ⟨25015,.quadratic (2852298134755298)⟩, ⟨25016,.quadratic (2852233345254718)⟩, ⟨25017,.quadratic (2852155041247742)⟩, ⟨25018,.quadratic (2852111595676906)⟩, ⟨25019,.quadratic (2852033465902022)⟩, ⟨25020,.quadratic (2851969049332042)⟩, ⟨25021,.quadratic (2851891101407332)⟩, ⟨25022,.quadratic (2851847943142140)⟩, ⟨25023,.quadratic (2851769997548885)⟩, ⟨25024,.quadratic (2851758237066085)⟩, ⟨25025,.quadratic (2851680206988802)⟩, ⟨25026,.quadratic (2851638065354222)⟩, ⟨25027,.quadratic (2851560212027666)⟩, ⟨25028,.quadratic (2851494702779849)⟩, ⟨25029,.quadratic (2851417029438732)⟩, ⟨25030,.quadratic (2851375761250920)⟩, ⟨25031,.quadratic (2851298266097032)⟩, ⟨25032,.quadratic (2851234135422293)⟩, ⟨25033,.quadratic (2851156820160607)⟩, ⟨25034,.quadratic (2851116792919556)⟩, ⟨25035,.quadratic (2851039483977497)⟩, ⟨25036,.quadratic (2851026153203277)⟩, ⟨25037,.quadratic (2850948756418700)⟩, ⟨25038,.quadratic (2850908800948857)⟩, ⟨25039,.quadratic (2850831585458200)⟩, ⟨25040,.quadratic (2850766358734644)⟩, ⟨25041,.quadratic (2850689320797464)⟩, ⟨25042,.quadratic (2850651195186741)⟩, ⟨25043,.quadratic (2850574340741465)⟩, ⟨25044,.quadratic (2850509489029169)⟩, ⟨25045,.quadratic (2850432811468213)⟩, ⟨25046,.quadratic (2850394984888490)⟩, ⟨25047,.quadratic (2850318317658787)⟩, ⟨25048,.quadratic (2850304417205000)⟩, ⟨25049,.quadratic (2850227659217265)⟩, ⟨25050,.quadratic (2850190862209352)⟩, ⟨25051,.quadratic (2850114290271687)⟩, ⟨25052,.quadratic (2850048336128252)⟩, ⟨25053,.quadratic (2849971939259075)⟩, ⟨25054,.quadratic (2849936028316515)⟩, ⟨25055,.quadratic (2849859818915335)⟩, ⟨25056,.quadratic (2849795253356181)⟩, ⟨25057,.quadratic (2849719218579745)⟩, ⟨25058,.quadratic (2849684569211195)⟩, ⟨25059,.quadratic (2849608548410316)⟩, ⟨25060,.quadratic (2849593062026152)⟩, ⟨25061,.quadratic (2849516946652409)⟩, ⟨25062,.quadratic (2849482371454130)⟩, ⟨25063,.quadratic (2849406446180068)⟩, ⟨25064,.quadratic (2849340773924379)⟩, ⟨25065,.quadratic (2849265021408506)⟩, ⟨25066,.quadratic (2849232300269863)⟩, ⟨25067,.quadratic (2849156739565846)⟩, ⟨25068,.quadratic (2849091442805395)⟩, ⟨25069,.quadratic (2849016053971157)⟩, ⟨25070,.quadratic (2848983642241096)⟩, ⟨25071,.quadratic (2848908270517819)⟩, ⟨25072,.quadratic (2848892207363568)⟩, ⟨25073,.quadratic (2848816738699923)⟩, ⟨25074,.quadratic (2848785369924408)⟩, ⟨25075,.quadratic (2848710095198850)⟩, ⟨25076,.quadratic (2848643684951763)⟩, ⟨25077,.quadratic (2848568580437055)⟩, ⟨25078,.quadratic (2848538110910342)⟩, ⟨25079,.quadratic (2848463201745555)⟩, ⟨25080,.quadratic (2848398190121307)⟩, ⟨25081,.quadratic (2848323451189166)⟩, ⟨25082,.quadratic (2848294261555338)⟩, ⟨25083,.quadratic (2848219543417208)⟩, ⟨25084,.quadratic (2848201875593990)⟩, ⟨25085,.quadratic (2848127057928179)⟩, ⟨25086,.quadratic (2848097949958011)⟩, ⟨25087,.quadratic (2848023329979096)⟩, ⟨25088,.quadratic (2847957202268034)⟩, ⟨25089,.quadratic (2847882750902422)⟩, ⟨25090,.quadratic (2847855514690840)⟩, ⟨25091,.quadratic (2847781263020450)⟩, ⟨25092,.quadratic (2847715512372558)⟩, ⟨25093,.quadratic (2847641428503664)⟩, ⟨25094,.quadratic (2847614512178403)⟩, ⟨25095,.quadratic (2847540452536032)⟩, ⟨25096,.quadratic (2847522200697527)⟩, ⟨25097,.quadratic (2847448038547132)⟩, ⟨25098,.quadratic (2847422173648745)⟩, ⟨25099,.quadratic (2847348213777433)⟩, ⟨25100,.quadratic (2847281340290505)⟩, ⟨25101,.quadratic (2847207546810085)⟩, ⟨25102,.quadratic (2847182595195863)⟩, ⟨25103,.quadratic (2847109005444331)⟩, ⟨25104,.quadratic (2847043542073432)⟩, ⟨25105,.quadratic (2846970118877671)⟩, ⟨25106,.quadratic (2846946467965449)⟩, ⟨25107,.quadratic (2846873072473309)⟩, ⟨25108,.quadratic (2846853200080865)⟩, ⟨25109,.quadratic (2846779699992373)⟩, ⟨25110,.quadratic (2846756135131849)⟩, ⟨25111,.quadratic (2846682840919409)⟩, ⟨25112,.quadratic (2846616251921161)⟩, ⟨25113,.quadratic (2846543123195014)⟩, ⟨25114,.quadratic (2846521454697893)⟩, ⟨25115,.quadratic (2846448534101944)⟩, ⟨25116,.quadratic (2846382324779514)⟩, ⟨25117,.quadratic (2846309569462418)⟩, ⟨25118,.quadratic (2846288235530750)⟩, ⟨25119,.quadratic (2846215510258559)⟩, ⟨25120,.quadratic (2846195044061678)⟩, ⟨25121,.quadratic (2846122212936887)⟩, ⟨25122,.quadratic (2846101943347304)⟩, ⟨25123,.quadratic (2846029321572894)⟩, ⟨25124,.quadratic (2845961979198302)⟩, ⟨25125,.quadratic (2845889522354506)⟩, ⟨25126,.quadratic (2845870179444649)⟩, ⟨25127,.quadratic (2845797933285959)⟩, ⟨25128,.quadratic (2845732011630007)⟩, ⟨25129,.quadratic (2845659930263685)⟩, ⟨25130,.quadratic (2845641913718152)⟩, ⟨25131,.quadratic (2845569864923920)⟩, ⟨25132,.quadratic (2845547760117835)⟩, ⟨25133,.quadratic (2845475603149902)⟩, ⟨25134,.quadratic (2845457668245461)⟩, ⟨30425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21622,.truncation 3⟩, ⟨27712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18108,.truncation 4⟩, ⟨23816,.truncation 2⟩, ⟨24999,.neighbor⟩, ⟨25135,.truncation 2⟩, ⟨31225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20512,.truncation 3⟩, ⟨21622,.neighbor⟩, ⟨27325,.truncation 1⟩, ⟨27712,.neighbor⟩, ⟨28512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18107,.truncation 4⟩, ⟨23816,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20498,.truncation 3⟩, ⟨21622,.neighbor⟩, ⟨27325,.truncation 1⟩, ⟨28512,.neighbor⟩, ⟨28644,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18107,.truncation 4⟩, ⟨23816,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32825,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20433,.truncation 3⟩, ⟨21622,.neighbor⟩, ⟨27325,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1390

private def plans : List Plan := [⟨Stage1389.overrides,Stage1389.pieces⟩, ⟨Stage1390.overrides,Stage1390.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1390 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3509 (ordinaryHeadBands% 3509,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1388 Rebate800OrdinaryScanReads1386To1388.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1388<headSlot k) (high : headSlot k≤1390) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1389 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1390 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1389=3509 by decide +kernel] at lower
  rw [show firstHeadScore 1390=3513 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3509≤k := lower.trans starts
  have beforeEnd : k<3521 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1388 1390
    Rebate800OrdinaryScanReads1386To1388.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1388To1390

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1390To1392

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1391

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18091,.truncation 4⟩, ⟨24987,.truncation 2⟩, ⟨24988,.quadratic (2853908147771342)⟩, ⟨24989,.quadratic (2853828770870436)⟩, ⟨24990,.quadratic (2853779755566644)⟩, ⟨24991,.quadratic (2853700548662256)⟩, ⟨24992,.quadratic (2853636717425816)⟩, ⟨24993,.quadratic (2853557692820608)⟩, ⟨24994,.quadratic (2853509534487503)⟩, ⟨24995,.quadratic (2853430680225219)⟩, ⟨24996,.quadratic (2853368213562082)⟩, ⟨24997,.quadratic (2853289542748665)⟩, ⟨24998,.quadratic (2853242599566479)⟩, ⟨24999,.quadratic (2853163927480198)⟩, ⟨25000,.quadratic (2853154811446958)⟩, ⟨25001,.quadratic (2853076058192499)⟩, ⟨25002,.quadratic (2853029180752019)⟩, ⟨25003,.quadratic (2852950598522427)⟩, ⟨25004,.quadratic (2852887053887613)⟩, ⟨25005,.quadratic (2852808654398419)⟩, ⟨25006,.quadratic (2852763578561846)⟩, ⟨25007,.quadratic (2852685351196837)⟩, ⟨25008,.quadratic (2852622180264960)⟩, ⟨25009,.quadratic (2852544135855751)⟩, ⟨25010,.quadratic (2852499346048507)⟩, ⟨25011,.quadratic (2852421301979310)⟩, ⟨25012,.quadratic (2852411633617493)⟩, ⟨25013,.quadratic (2852333507130468)⟩, ⟨25014,.quadratic (2852289726189611)⟩, ⟨25015,.quadratic (2852211773420880)⟩, ⟨25016,.quadratic (2852147516772318)⟩, ⟨25017,.quadratic (2852069745723292)⟩, ⟨25018,.quadratic (2852026833160218)⟩, ⟨25019,.quadratic (2851949237151342)⟩, ⟨25020,.quadratic (2851886355292277)⟩, ⟨25021,.quadratic (2851808940953282)⟩, ⟨25022,.quadratic (2851767263097592)⟩, ⟨25023,.quadratic (2851689852800342)⟩, ⟨25024,.quadratic (2851678626880209)⟩, ⟨25025,.quadratic (2851601131486452)⟩, ⟨25026,.quadratic (2851559524760240)⟩, ⟨25027,.quadratic (2851482207347242)⟩, ⟨25028,.quadratic (2851418237494547)⟩, ⟨25029,.quadratic (2851341099740031)⟩, ⟨25030,.quadratic (2851301315169058)⟩, ⟨25031,.quadratic (2851224357316272)⟩, ⟨25032,.quadratic (2851160763035478)⟩, ⟨25033,.quadratic (2851083984311225)⟩, ⟨25034,.quadratic (2851044493755409)⟩, ⟨25035,.quadratic (2850967722615137)⟩, ⟨25036,.quadratic (2850955935895644)⟩, ⟨25037,.quadratic (2850879076632996)⟩, ⟨25038,.quadratic (2850840608158823)⟩, ⟨25039,.quadratic (2850763931750707)⟩, ⟨25040,.quadratic (2850699243240646)⟩, ⟨25041,.quadratic (2850622743724646)⟩, ⟨25042,.quadratic (2850585156707482)⟩, ⟨25043,.quadratic (2850508841746282)⟩, ⟨25044,.quadratic (2850445538400938)⟩, ⟨25045,.quadratic (2850369400351885)⟩, ⟨25046,.quadratic (2850333069155599)⟩, ⟨25047,.quadratic (2850256942527444)⟩, ⟨25048,.quadratic (2850243582025136)⟩, ⟨25049,.quadratic (2850167364181911)⟩, ⟨25050,.quadratic (2850131107440031)⟩, ⟨25051,.quadratic (2850055076175114)⟩, ⟨25052,.quadratic (2849990674361487)⟩, ⟨25053,.quadratic (2849914818002294)⟩, ⟨25054,.quadratic (2849880403251826)⟩, ⟨25055,.quadratic (2849804735367468)⟩, ⟨25056,.quadratic (2849740710329026)⟩, ⟨25057,.quadratic (2849665216568120)⟩, ⟨25058,.quadratic (2849631108407677)⟩, ⟨25059,.quadratic (2849555629124277)⟩, ⟨25060,.quadratic (2849541699005255)⟩, ⟨25061,.quadratic (2849466125436915)⟩, ⟨25062,.quadratic (2849433054473362)⟩, ⟨25063,.quadratic (2849357671754247)⟩, ⟨25064,.quadratic (2849292540816464)⟩, ⟨25065,.quadratic (2849217330378508)⟩, ⟨25066,.quadratic (2849185151300856)⟩, ⟨25067,.quadratic (2849110133270185)⟩, ⟨25068,.quadratic (2849046396937826)⟩, ⟨25069,.quadratic (2848971550739773)⟩, ⟨25070,.quadratic (2848940647476110)⟩, ⟨25071,.quadratic (2848865819443397)⟩, ⟨25072,.quadratic (2848850298899449)⟩, ⟨25073,.quadratic (2848775373748173)⟩, ⟨25074,.quadratic (2848744548801698)⟩, ⟨25075,.quadratic (2848669818103172)⟩, ⟨25076,.quadratic (2848604973047667)⟩, ⟨25077,.quadratic (2848530413099775)⟩, ⟨25078,.quadratic (2848501455395494)⟩, ⟨25079,.quadratic (2848427091670950)⟩, ⟨25080,.quadratic (2848362624639597)⟩, ⟨25081,.quadratic (2848288431294393)⟩, ⟨25082,.quadratic (2848259787005780)⟩, ⟨25083,.quadratic (2848185614875951)⟩, ⟨25084,.quadratic (2848169517380075)⟩, ⟨25085,.quadratic (2848095245969334)⟩, ⟨25086,.quadratic (2848067651301540)⟩, ⟨25087,.quadratic (2847993578818005)⟩, ⟨25088,.quadratic (2847927997716245)⟩, ⟨25089,.quadratic (2847854093508399)⟩, ⟨25090,.quadratic (2847827404379257)⟩, ⟨25091,.quadratic (2847753700728349)⟩, ⟨25092,.quadratic (2847689525707933)⟩, ⟨25093,.quadratic (2847615990367158)⟩, ⟨25094,.quadratic (2847590592185329)⟩, ⟨25095,.quadratic (2847517081753643)⟩, ⟨25096,.quadratic (2847499378455836)⟩, ⟨25097,.quadratic (2847425765915343)⟩, ⟨25098,.quadratic (2847400450230376)⟩, ⟨25099,.quadratic (2847327040064604)⟩, ⟨25100,.quadratic (2847261746890858)⟩, ⟨25101,.quadratic (2847188504098437)⟩, ⟨25102,.quadratic (2847165078924531)⟩, ⟨25103,.quadratic (2847092040564342)⟩, ⟨25104,.quadratic (2847027127868470)⟩, ⟨25105,.quadratic (2846954256521726)⟩, ⟨25106,.quadratic (2846931157120116)⟩, ⟨25107,.quadratic (2846858314158391)⟩, ⟨25108,.quadratic (2846840027787485)⟩, ⟨25109,.quadratic (2846767081186980)⟩, ⟨25110,.quadratic (2846745045039672)⟩, ⟨25111,.quadratic (2846672304713873)⟩, ⟨25112,.quadratic (2846606268611986)⟩, ⟨25113,.quadratic (2846533694892442)⟩, ⟨25114,.quadratic (2846512580884932)⟩, ⟨25115,.quadratic (2846440214821587)⟩, ⟨25116,.quadratic (2846375596026579)⟩, ⟨25117,.quadratic (2846303396617845)⟩, ⟨25118,.quadratic (2846283596834764)⟩, ⟨25119,.quadratic (2846211427378536)⟩, ⟨25120,.quadratic (2846191515362232)⟩, ⟨25121,.quadratic (2846119240721839)⟩, ⟨25122,.quadratic (2846099526638511)⟩, ⟨25123,.quadratic (2846027460981931)⟩, ⟨25124,.quadratic (2845961713036397)⟩, ⟨30421,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21608,.truncation 3⟩, ⟨27704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18090,.truncation 4⟩, ⟨23804,.truncation 2⟩, ⟨24987,.neighbor⟩, ⟨25125,.truncation 2⟩, ⟨31221,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20497,.truncation 3⟩, ⟨21608,.neighbor⟩, ⟨27317,.truncation 1⟩, ⟨27704,.neighbor⟩, ⟨28504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18089,.truncation 4⟩, ⟨23804,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32021,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20482,.truncation 3⟩, ⟨21608,.neighbor⟩, ⟨27317,.truncation 1⟩, ⟨28504,.neighbor⟩, ⟨28640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18089,.truncation 4⟩, ⟨23804,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32821,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20418,.truncation 3⟩, ⟨21608,.neighbor⟩, ⟨27317,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1391

namespace Stage1392

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18072,.truncation 4⟩, ⟨24975,.truncation 2⟩, ⟨24976,.quadratic (2854562413026730)⟩, ⟨24977,.quadratic (2854482944144216)⟩, ⟨24978,.quadratic (2854432330496913)⟩, ⟨24979,.quadratic (2854353030055978)⟩, ⟨24980,.quadratic (2854290428787105)⟩, ⟨24981,.quadratic (2854211310751879)⟩, ⟨24982,.quadratic (2854161548991982)⟩, ⟨24983,.quadratic (2854082600045534)⟩, ⟨24984,.quadratic (2854021359753506)⟩, ⟨24985,.quadratic (2853942594137779)⟩, ⟨24986,.quadratic (2853894042347635)⟩, ⟨24987,.quadratic (2853815275557248)⟩, ⟨24988,.quadratic (2853808229603793)⟩, ⟨24989,.quadratic (2853729382614733)⟩, ⟨24990,.quadratic (2853680896950491)⟩, ⟨24991,.quadratic (2853602219736241)⟩, ⟨24992,.quadratic (2853539909718834)⟩, ⟨24993,.quadratic (2853461415603827)⟩, ⟨24994,.quadratic (2853414722316728)⟩, ⟨24995,.quadratic (2853336398757791)⟩, ⟨24996,.quadratic (2853274462598981)⟩, ⟨24997,.quadratic (2853196322728426)⟩, ⟨24998,.quadratic (2853149910369606)⟩, ⟨24999,.quadratic (2853071769185504)⟩, ⟨25000,.quadratic (2853064178630781)⟩, ⟨25001,.quadratic (2852985956864530)⟩, ⟨25002,.quadratic (2852940550418838)⟩, ⟨25003,.quadratic (2852862500067168)⟩, ⟨25004,.quadratic (2852799486943675)⟩, ⟨25005,.quadratic (2852721619297838)⟩, ⟨25006,.quadratic (2852677075285867)⟩, ⟨25007,.quadratic (2852599380142777)⟩, ⟨25008,.quadratic (2852537738443934)⟩, ⟨25009,.quadratic (2852460226335453)⟩, ⟨25010,.quadratic (2852416911365329)⟩, ⟨25011,.quadratic (2852339400728818)⟩, ⟨25012,.quadratic (2852330265291789)⟩, ⟨25013,.quadratic (2852252671690759)⟩, ⟨25014,.quadratic (2852209423878213)⟩, ⟨25015,.quadratic (2852132005225018)⟩, ⟨25016,.quadratic (2852069282481904)⟩, ⟨25017,.quadratic (2851992045338720)⟩, ⟨25018,.quadratic (2851950612470125)⟩, ⟨25019,.quadratic (2851873552060308)⟩, ⟨25020,.quadratic (2851811204945507)⟩, ⟨25021,.quadratic (2851734325528506)⟩, ⟨25022,.quadratic (2851693182864117)⟩, ⟨25023,.quadratic (2851616308753890)⟩, ⟨25024,.quadratic (2851606621321833)⟩, ⟨25025,.quadratic (2851529661686900)⟩, ⟨25026,.quadratic (2851489537568568)⟩, ⟨25027,.quadratic (2851412757632774)⟩, ⟨25028,.quadratic (2851349324528959)⟩, ⟨25029,.quadratic (2851272723621989)⟩, ⟨25030,.quadratic (2851233475934216)⟩, ⟨25031,.quadratic (2851157056046813)⟩, ⟨25032,.quadratic (2851095004763658)⟩, ⟨25033,.quadratic (2851018763777298)⟩, ⟨25034,.quadratic (2850980759413214)⟩, ⟨25035,.quadratic (2850904527499508)⟩, ⟨25036,.quadratic (2850893279222489)⟩, ⟨25037,.quadratic (2850816958739532)⟩, ⟨25038,.quadratic (2850779029182980)⟩, ⟨25039,.quadratic (2850702892238440)⟩, ⟨25040,.quadratic (2850639751014459)⟩, ⟨25041,.quadratic (2850563791085339)⟩, ⟨25042,.quadratic (2850527698327317)⟩, ⟨25043,.quadratic (2850451923731871)⟩, ⟨25044,.quadratic (2850389159963515)⟩, ⟨25045,.quadratic (2850313561794772)⟩, ⟨25046,.quadratic (2850277770617149)⟩, ⟨25047,.quadratic (2850202184384514)⟩, ⟨25048,.quadratic (2850190374846358)⟩, ⟨25049,.quadratic (2850114697431884)⟩, ⟨25050,.quadratic (2850079935592114)⟩, ⟨25051,.quadratic (2850004445644041)⟩, ⟨25052,.quadratic (2849940584220233)⟩, ⟨25053,.quadratic (2849865268724813)⟩, ⟨25054,.quadratic (2849831395005559)⟩, ⟨25055,.quadratic (2849756268590126)⟩, ⟨25056,.quadratic (2849693798450357)⟩, ⟨25057,.quadratic (2849618846170666)⟩, ⟨25058,.quadratic (2849586241038913)⟩, ⟨25059,.quadratic (2849511304155567)⟩, ⟨25060,.quadratic (2849497915213264)⟩, ⟨25061,.quadratic (2849422883543949)⟩, ⟨25062,.quadratic (2849390354667446)⟩, ⟨25063,.quadratic (2849315514512759)⟩, ⟨25064,.quadratic (2849251942919844)⟩, ⟨25065,.quadratic (2849177275305107)⟩, ⟨25066,.quadratic (2849146603889551)⟩, ⟨25067,.quadratic (2849072129772200)⟩, ⟨25068,.quadratic (2849008936275753)⟩, ⟨25069,.quadratic (2848934633904019)⟩, ⟨25070,.quadratic (2848904274586941)⟩, ⟨25071,.quadratic (2848829990787433)⟩, ⟨25072,.quadratic (2848816034631406)⟩, ⟨25073,.quadratic (2848741654360914)⟩, ⟨25074,.quadratic (2848712340268430)⟩, ⟨25075,.quadratic (2848638155258298)⟩, ⟨25076,.quadratic (2848573855123402)⟩, ⟨25077,.quadratic (2848499840764106)⟩, ⟨25078,.quadratic (2848471428478886)⟩, ⟨25079,.quadratic (2848397611162290)⟩, ⟨25080,.quadratic (2848334713703163)⟩, ⟨25081,.quadratic (2848261066813120)⟩, ⟨25082,.quadratic (2848233934950111)⟩, ⟨25083,.quadratic (2848160310593866)⟩, ⟨25084,.quadratic (2848144760188707)⟩, ⟨25085,.quadratic (2848071036512662)⟩, ⟨25086,.quadratic (2848043989488416)⟩, ⟨25087,.quadratic (2847970465182729)⟩, ⟨25088,.quadratic (2847906458708188)⟩, ⟨25089,.quadratic (2847833103473062)⟩, ⟨25090,.quadratic (2847807931654998)⟩, ⟨25091,.quadratic (2847734777388996)⟩, ⟨25092,.quadratic (2847671151146867)⟩, ⟨25093,.quadratic (2847598165787428)⟩, ⟨25094,.quadratic (2847573317122751)⟩, ⟨25095,.quadratic (2847500356998624)⟩, ⟨25096,.quadratic (2847484233485226)⟩, ⟨25097,.quadratic (2847411172290951)⟩, ⟨25098,.quadratic (2847387382639225)⟩, ⟨25099,.quadratic (2847314524758883)⟩, ⟨25100,.quadratic (2847249782852248)⟩, ⟨25101,.quadratic (2847177092846501)⟩, ⟨25102,.quadratic (2847154220209662)⟩, ⟨25103,.quadratic (2847081734767596)⟩, ⟨25104,.quadratic (2847018407134464)⟩, ⟨25105,.quadratic (2846946089972859)⟩, ⟨25106,.quadratic (2846924518680126)⟩, ⟨25107,.quadratic (2846852229842118)⟩, ⟨25108,.quadratic (2846834496445959)⟩, ⟨25109,.quadratic (2846762105024440)⟩, ⟨25110,.quadratic (2846740623134247)⟩, ⟨25111,.quadratic (2846668437231141)⟩, ⟨25112,.quadratic (2846603990388457)⟩, ⟨25113,.quadratic (2846531972406099)⟩, ⟨25114,.quadratic (2846512391134623)⟩, ⟨30417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21595,.truncation 3⟩, ⟨27696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18072,.truncation 4⟩, ⟨23792,.truncation 2⟩, ⟨24975,.neighbor⟩, ⟨25115,.truncation 2⟩, ⟨31217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20481,.truncation 3⟩, ⟨21595,.neighbor⟩, ⟨27309,.truncation 1⟩, ⟨27696,.neighbor⟩, ⟨28496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18071,.truncation 4⟩, ⟨23792,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20466,.truncation 3⟩, ⟨21595,.neighbor⟩, ⟨27309,.truncation 1⟩, ⟨28496,.neighbor⟩, ⟨28633,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18071,.truncation 4⟩, ⟨23792,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32817,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20402,.truncation 3⟩, ⟨21595,.neighbor⟩, ⟨27309,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1392

private def plans : List Plan := [⟨Stage1391.overrides,Stage1391.pieces⟩, ⟨Stage1392.overrides,Stage1392.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1392 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3517 (ordinaryHeadBands% 3517,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1390 Rebate800OrdinaryScanReads1388To1390.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1390<headSlot k) (high : headSlot k≤1392) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1391 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1392 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1391=3517 by decide +kernel] at lower
  rw [show firstHeadScore 1392=3521 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3517≤k := lower.trans starts
  have beforeEnd : k<3529 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1390 1392
    Rebate800OrdinaryScanReads1388To1390.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1390To1392

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1392To1394

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1393

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18056,.truncation 4⟩, ⟨24963,.truncation 2⟩, ⟨24964,.quadratic (2855215815814399)⟩, ⟨24965,.quadratic (2855136256491664)⟩, ⟨24966,.quadratic (2855084058012950)⟩, ⟨24967,.quadratic (2855004665757975)⟩, ⟨24968,.quadratic (2854943285765084)⟩, ⟨24969,.quadratic (2854864075720180)⟩, ⟨24970,.quadratic (2854812723305664)⟩, ⟨24971,.quadratic (2854733680974630)⟩, ⟨24972,.quadratic (2854673657877385)⟩, ⟨24973,.quadratic (2854594798857496)⟩, ⟨24974,.quadratic (2854544650410539)⟩, ⟨24975,.quadratic (2854465789271531)⟩, ⟨24976,.quadratic (2854460798616617)⟩, ⟨24977,.quadratic (2854381858120998)⟩, ⟨24978,.quadratic (2854331773043007)⟩, ⟨24979,.quadratic (2854253001020902)⟩, ⟨24980,.quadratic (2854191915438375)⟩, ⟨24981,.quadratic (2854113326699531)⟩, ⟨24982,.quadratic (2854065027952891)⟩, ⟨24983,.quadratic (2853986608397128)⟩, ⟨24984,.quadratic (2853925897447919)⟩, ⟨24985,.quadratic (2853847661624720)⟩, ⟨24986,.quadratic (2853799639373433)⟩, ⟨24987,.quadratic (2853721402205160)⟩, ⟨24988,.quadratic (2853715876349134)⟩, ⟨24989,.quadratic (2853637559877288)⟩, ⟨24990,.quadratic (2853590538309888)⟩, ⟨24991,.quadratic (2853512391758866)⟩, ⟨24992,.quadratic (2853450612068367)⟩, ⟨24993,.quadratic (2853372648830642)⟩, ⟨24994,.quadratic (2853326486260550)⟩, ⟨24995,.quadratic (2853248693461495)⟩, ⟨24996,.quadratic (2853188281422719)⟩, ⟨24997,.quadratic (2853110672777738)⟩, ⟨24998,.quadratic (2853065730098239)⟩, ⟨24999,.quadratic (2852988120651017)⟩, ⟨25000,.quadratic (2852981061558970)⟩, ⟨25001,.quadratic (2852903371406133)⟩, ⟨25002,.quadratic (2852858496641515)⟩, ⟨25003,.quadratic (2852780978636027)⟩, ⟨25004,.quadratic (2852719493685892)⟩, ⟨25005,.quadratic (2852642158269106)⟩, ⟨25006,.quadratic (2852599088144277)⟩, ⟨25007,.quadratic (2852521926782325)⟩, ⟨25008,.quadratic (2852460818340520)⟩, ⟨25009,.quadratic (2852383839437695)⟩, ⟨25010,.quadratic (2852341057956473)⟩, ⟨25011,.quadratic (2852264081738474)⟩, ⟨25012,.quadratic (2852256479252252)⟩, ⟨25013,.quadratic (2852179419795031)⟩, ⟨25014,.quadratic (2852137650885474)⟩, ⟨25015,.quadratic (2852060768103865)⟩, ⟨25016,.quadratic (2851998580339189)⟩, ⟨25017,.quadratic (2851921878289972)⟩, ⟨25018,.quadratic (2851880980681196)⟩, ⟨25019,.quadratic (2851804456634617)⟩, ⟨25020,.quadratic (2851743647223186)⟩, ⟨25021,.quadratic (2851667303874623)⟩, ⟨25022,.quadratic (2851627642940728)⟩, ⟨25023,.quadratic (2851551306470644)⟩, ⟨25024,.quadratic (2851542155874707)⟩, ⟨25025,.quadratic (2851465733302812)⟩, ⟨25026,.quadratic (2851426146342679)⟩, ⟨25027,.quadratic (2851349904516506)⟩, ⟨25028,.quadratic (2851288013497079)⟩, ⟨25029,.quadratic (2851211950685895)⟩, ⟨25030,.quadratic (2851174188436321)⟩, ⟨25031,.quadratic (2851098307754575)⟩, ⟨25032,.quadratic (2851036794980287)⟩, ⟨25033,.quadratic (2850961092848344)⟩, ⟨25034,.quadratic (2850923627364275)⟩, ⟨25035,.quadratic (2850847934679417)⟩, ⟨25036,.quadratic (2850838232169999)⟩, ⟨25037,.quadratic (2850762451010250)⟩, ⟨25038,.quadratic (2850726014381913)⟩, ⟨25039,.quadratic (2850650417526206)⟩, ⟨25040,.quadratic (2850587815665006)⟩, ⟨25041,.quadratic (2850512395535265)⟩, ⟨25042,.quadratic (2850476842592856)⟩, ⟨25043,.quadratic (2850401608194001)⟩, ⟨25044,.quadratic (2850340394110860)⟩, ⟨25045,.quadratic (2850265336219319)⟩, ⟨25046,.quadratic (2850231038683507)⟩, ⟨25047,.quadratic (2850155993718864)⟩, ⟨25048,.quadratic (2850144724358910)⟩, ⟨25049,.quadratic (2850069587485120)⟩, ⟨25050,.quadratic (2850035366565273)⟩, ⟨25051,.quadratic (2849960417932024)⟩, ⟨25052,.quadratic (2849898110114206)⟩, ⟨25053,.quadratic (2849823335921575)⟩, ⟨25054,.quadratic (2849790964164975)⟩, ⟨25055,.quadratic (2849716380040628)⟩, ⟨25056,.quadratic (2849654451152474)⟩, ⟨25057,.quadratic (2849580040958681)⟩, ⟨25058,.quadratic (2849547978207189)⟩, ⟨25059,.quadratic (2849473584111200)⟩, ⟨25060,.quadratic (2849461753583445)⟩, ⟨25061,.quadratic (2849387265050644)⟩, ⟨25062,.quadratic (2849356242858008)⟩, ⟨25063,.quadratic (2849281946821695)⟩, ⟨25064,.quadratic (2849218918422007)⟩, ⟨25065,.quadratic (2849144794947002)⟩, ⟨25066,.quadratic (2849114667609198)⟩, ⟨25067,.quadratic (2849040737973387)⟩, ⟨25068,.quadratic (2848979108032867)⟩, ⟨25069,.quadratic (2848905350543500)⟩, ⟨25070,.quadratic (2848876501056722)⟩, ⟨25071,.quadratic (2848802763344027)⟩, ⟨25072,.quadratic (2848789352517841)⟩, ⟨25073,.quadratic (2848715518035858)⟩, ⟨25074,.quadratic (2848686749585111)⟩, ⟨25075,.quadratic (2848613111260954)⟩, ⟨25076,.quadratic (2848550380016073)⟩, ⟨25077,.quadratic (2848476912687681)⟩, ⟨25078,.quadratic (2848450012290885)⟩, ⟨25079,.quadratic (2848376742905446)⟩, ⟨25080,.quadratic (2848314392705013)⟩, ⟨25081,.quadratic (2848241293993363)⟩, ⟨25082,.quadratic (2848214710043513)⟩, ⟨25083,.quadratic (2848141634039421)⟩, ⟨25084,.quadratic (2848127657332607)⟩, ⟨25085,.quadratic (2848054482999914)⟩, ⟨25086,.quadratic (2848028952489740)⟩, ⟨25087,.quadratic (2847955978169471)⟩, ⟨25088,.quadratic (2847892521115254)⟩, ⟨25089,.quadratic (2847819716518406)⟩, ⟨25090,.quadratic (2847795094918982)⟩, ⟨25091,.quadratic (2847722491853117)⟩, ⟨25092,.quadratic (2847660444816539)⟩, ⟨25093,.quadratic (2847588011738757)⟩, ⟨25094,.quadratic (2847564689024040)⟩, ⟨25095,.quadratic (2847492281571483)⟩, ⟨25096,.quadratic (2847476709541608)⟩, ⟨25097,.quadratic (2847404201829504)⟩, ⟨25098,.quadratic (2847380965218241)⟩, ⟨25099,.quadratic (2847308660493053)⟩, ⟨25100,.quadratic (2847245502554408)⟩, ⟨25101,.quadratic (2847173366905860)⟩, ⟨25102,.quadratic (2847152021039317)⟩, ⟨25103,.quadratic (2847080089610802)⟩, ⟨25104,.quadratic (2847017314863307)⟩, ⟨25105,.quadratic (2846945552709948)⟩, ⟨30413,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21582,.truncation 3⟩, ⟨27688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18055,.truncation 4⟩, ⟨23780,.truncation 2⟩, ⟨24963,.neighbor⟩, ⟨25106,.truncation 2⟩, ⟨31213,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20464,.truncation 3⟩, ⟨21582,.neighbor⟩, ⟨27301,.truncation 1⟩, ⟨27688,.neighbor⟩, ⟨28488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18055,.truncation 4⟩, ⟨23780,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32013,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20451,.truncation 3⟩, ⟨20456,.neighbor⟩, ⟨20457,.truncation 3⟩, ⟨20458,.neighbor⟩, ⟨20459,.truncation 3⟩, ⟨21582,.neighbor⟩, ⟨27301,.truncation 1⟩, ⟨28488,.neighbor⟩, ⟨28627,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18054,.truncation 4⟩, ⟨23780,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32813,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20386,.truncation 3⟩, ⟨21582,.neighbor⟩, ⟨27301,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1393

namespace Stage1394

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18038,.truncation 4⟩, ⟨24951,.truncation 2⟩, ⟨24952,.quadratic (2855868357878942)⟩, ⟨24953,.quadratic (2855788708202042)⟩, ⟨24954,.quadratic (2855734937806894)⟩, ⟨24955,.quadratic (2855655453804516)⟩, ⟨24956,.quadratic (2855595285851210)⟩, ⟨24957,.quadratic (2855515984488723)⟩, ⟨24958,.quadratic (2855463056253011)⟩, ⟨24959,.quadratic (2855383921106960)⟩, ⟨24960,.quadratic (2855325105931938)⟩, ⟨24961,.quadratic (2855246154292939)⟩, ⟨24962,.quadratic (2855194419180588)⟩, ⟨24963,.quadratic (2855115464707193)⟩, ⟨24964,.quadratic (2855112514570876)⟩, ⟨24965,.quadratic (2855033481878677)⟩, ⟨24966,.quadratic (2854981810300268)⟩, ⟨24967,.quadratic (2854902944883070)⟩, ⟨24968,.quadratic (2854843074831003)⟩, ⟨24969,.quadratic (2854764392637520)⟩, ⟨24970,.quadratic (2854714498044288)⟩, ⟨24971,.quadratic (2854635983937471)⟩, ⟨24972,.quadratic (2854576488842883)⟩, ⟨24973,.quadratic (2854498158412895)⟩, ⟨24974,.quadratic (2854448538430871)⟩, ⟨24975,.quadratic (2854370205681365)⟩, ⟨24976,.quadratic (2854366729555673)⟩, ⟨24977,.quadratic (2854288318237398)⟩, ⟨24978,.quadratic (2854239695012824)⟩, ⟨24979,.quadratic (2854161452313258)⟩, ⟨24980,.quadratic (2854100896077769)⟩, ⟨24981,.quadratic (2854022837158591)⟩, ⟨24982,.quadratic (2853975068063173)⟩, ⟨24983,.quadratic (2853897178090008)⟩, ⟨24984,.quadratic (2853837985937795)⟩, ⟨24985,.quadratic (2853760280566078)⟩, ⟨24986,.quadratic (2853713721245994)⟩, ⟨24987,.quadratic (2853636014598535)⟩, ⟨24988,.quadratic (2853631018841035)⟩, ⟨24989,.quadratic (2853553232984420)⟩, ⟨24990,.quadratic (2853506741886335)⟩, ⟨24991,.quadratic (2853429125955080)⟩, ⟨24992,.quadratic (2853368869209397)⟩, ⟨24993,.quadratic (2853291436967875)⟩, ⟨24994,.quadratic (2853246742869330)⟩, ⟨24995,.quadratic (2853169481931117)⟩, ⟨24996,.quadratic (2853109601427704)⟩, ⟨24997,.quadratic (2853032524324772)⟩, ⟨24998,.quadratic (2852988113446669)⟩, ⟨24999,.quadratic (2852911036693864)⟩, ⟨25000,.quadratic (2852905504977051)⟩, ⟨25001,.quadratic (2852828347372414)⟩, ⟨25002,.quadratic (2852784945786845)⟩, ⟨25003,.quadratic (2852707961864435)⟩, ⟨25004,.quadratic (2852647010351904)⟩, ⟨25005,.quadratic (2852570208378157)⟩, ⟨25006,.quadratic (2852527672023966)⟩, ⟨25007,.quadratic (2852451045353100)⟩, ⟨25008,.quadratic (2852391468962792)⟩, ⟨25009,.quadratic (2852315024375633)⟩, ⟨25010,.quadratic (2852273720794440)⟩, ⟨25011,.quadratic (2852197280623452)⟩, ⟨25012,.quadratic (2852190213469137)⟩, ⟨25013,.quadratic (2852113689414873)⟩, ⟨25014,.quadratic (2852072455962638)⟩, ⟨25015,.quadratic (2851996109707445)⟩, ⟨25016,.quadratic (2851935458596867)⟩, ⟨25017,.quadratic (2851859292831232)⟩, ⟨25018,.quadratic (2851819876154729)⟩, ⟨25019,.quadratic (2851743889891843)⟩, ⟨25020,.quadratic (2851683617544939)⟩, ⟨25021,.quadratic (2851607811616678)⟩, ⟨25022,.quadratic (2851568688163913)⟩, ⟨25023,.quadratic (2851492889783105)⟩, ⟨25024,.quadratic (2851485280198355)⟩, ⟨25025,.quadratic (2851409395796663)⟩, ⟨25026,.quadratic (2851371293162533)⟩, ⟨25027,.quadratic (2851295590307353)⟩, ⟨25028,.quadratic (2851234237424075)⟩, ⟨25029,.quadratic (2851158713204362)⟩, ⟨25030,.quadratic (2851121489588838)⟩, ⟨25031,.quadratic (2851046147860269)⟩, ⟨25032,.quadratic (2850986179497848)⟩, ⟨25033,.quadratic (2850911016608400)⟩, ⟨25034,.quadratic (2850875042768232)⟩, ⟨25035,.quadratic (2850799889973402)⟩, ⟨25036,.quadratic (2850790726696269)⟩, ⟨25037,.quadratic (2850715485184605)⟩, ⟨25038,.quadratic (2850679588196028)⟩, ⟨25039,.quadratic (2850604531488805)⟩, ⟨25040,.quadratic (2850543477956008)⟩, ⟨25041,.quadratic (2850468597781073)⟩, ⟨25042,.quadratic (2850434537288080)⟩, ⟨25043,.quadratic (2850359844002899)⟩, ⟨25044,.quadratic (2850299169957378)⟩, ⟨25045,.quadratic (2850224652428949)⟩, ⟨25046,.quadratic (2850190895839016)⟩, ⟨25047,.quadratic (2850116392081102)⟩, ⟨25048,.quadratic (2850106675252715)⟩, ⟨25049,.quadratic (2850032079868267)⟩, ⟨25050,.quadratic (2849999360114096)⟩, ⟨25051,.quadratic (2849924953994068)⟩, ⟨25052,.quadratic (2849863187652623)⟩, ⟨25053,.quadratic (2849788955858585)⟩, ⟨25054,.quadratic (2849757126599194)⟩, ⟨25055,.quadratic (2849683085467289)⟩, ⟨25056,.quadratic (2849622714197437)⟩, ⟨25057,.quadratic (2849548847452961)⟩, ⟨25058,.quadratic (2849518290423459)⟩, ⟨25059,.quadratic (2849444440693124)⟩, ⟨25060,.quadratic (2849433153684901)⟩, ⟨25061,.quadratic (2849359209293382)⟩, ⟨25062,.quadratic (2849328731251816)⟩, ⟨25063,.quadratic (2849254980095245)⟩, ⟨25064,.quadratic (2849193514503590)⟩, ⟨25065,.quadratic (2849119936110731)⟩, ⟨25066,.quadratic (2849091317730791)⟩, ⟨25067,.quadratic (2849017934458776)⟩, ⟨25068,.quadratic (2848956850327329)⟩, ⟨25069,.quadratic (2848883639200989)⟩, ⟨25070,.quadratic (2848855335914852)⟩, ⟨25071,.quadratic (2848782145045872)⟩, ⟨25072,.quadratic (2848770302117284)⟩, ⟨25073,.quadratic (2848697015108902)⟩, ⟨25074,.quadratic (2848669757720813)⟩, ⟨25075,.quadratic (2848596667501311)⟩, ⟨25076,.quadratic (2848534483751949)⟩, ⟨25077,.quadratic (2848461564971962)⟩, ⟨25078,.quadratic (2848435212791044)⟩, ⟨25079,.quadratic (2848362492357578)⟩, ⟨25080,.quadratic (2848301715332764)⟩, ⟨25081,.quadratic (2848229166620060)⟩, ⟨25082,.quadratic (2848204098786567)⟩, ⟨25083,.quadratic (2848131573658104)⟩, ⟨25084,.quadratic (2848118146960816)⟩, ⟨25085,.quadratic (2848045524199863)⟩, ⟨25086,.quadratic (2848020544930368)⟩, ⟨25087,.quadratic (2847948122195765)⟩, ⟨25088,.quadratic (2847886243396066)⟩, ⟨25089,.quadratic (2847813991774498)⟩, ⟨25090,.quadratic (2847790895521970)⟩, ⟨25091,.quadratic (2847718845363844)⟩, ⟨25092,.quadratic (2847657349889026)⟩, ⟨25093,.quadratic (2847585470465016)⟩, ⟨25094,.quadratic (2847562700559269)⟩, ⟨25095,.quadratic (2847490846152086)⟩, ⟨30409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21568,.truncation 3⟩, ⟨27680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18037,.truncation 4⟩, ⟨23768,.truncation 2⟩, ⟨24951,.neighbor⟩, ⟨25096,.truncation 2⟩, ⟨31209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20449,.truncation 3⟩, ⟨21568,.neighbor⟩, ⟨27293,.truncation 1⟩, ⟨27680,.neighbor⟩, ⟨28480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18037,.truncation 4⟩, ⟨23768,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20435,.truncation 3⟩, ⟨20436,.neighbor⟩, ⟨20447,.truncation 3⟩, ⟨21568,.neighbor⟩, ⟨27293,.truncation 1⟩, ⟨28480,.neighbor⟩, ⟨28623,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18037,.truncation 4⟩, ⟨23768,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32809,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20370,.truncation 3⟩, ⟨21568,.neighbor⟩, ⟨27293,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1394

private def plans : List Plan := [⟨Stage1393.overrides,Stage1393.pieces⟩, ⟨Stage1394.overrides,Stage1394.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1394 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3525 (ordinaryHeadBands% 3525,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1392 Rebate800OrdinaryScanReads1390To1392.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1392<headSlot k) (high : headSlot k≤1394) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1393 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1394 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1393=3525 by decide +kernel] at lower
  rw [show firstHeadScore 1394=3529 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3525≤k := lower.trans starts
  have beforeEnd : k<3537 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1392 1394
    Rebate800OrdinaryScanReads1390To1392.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1392To1394

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1394To1396

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1395

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18020,.truncation 4⟩, ⟨24939,.truncation 2⟩, ⟨24940,.quadratic (2856520042356854)⟩, ⟨24941,.quadratic (2856440303525902)⟩, ⟨24942,.quadratic (2856384970976431)⟩, ⟨24943,.quadratic (2856305396287796)⟩, ⟨24944,.quadratic (2856246431690614)⟩, ⟨24945,.quadratic (2856167039771262)⟩, ⟨24946,.quadratic (2856112543715276)⟩, ⟨24947,.quadratic (2856033316611793)⟩, ⟨24948,.quadratic (2855975700979252)⟩, ⟨24949,.quadratic (2855896657438205)⟩, ⟨24950,.quadratic (2855843349911319)⟩, ⟨24951,.quadratic (2855764302676739)⟩, ⟨24952,.quadratic (2855763381230241)⟩, ⟨24953,.quadratic (2855684256702635)⟩, ⟨24954,.quadratic (2855631011368920)⟩, ⟨24955,.quadratic (2855552052540170)⟩, ⟨24956,.quadratic (2855493388587643)⟩, ⟨24957,.quadratic (2855414613383049)⟩, ⟨24958,.quadratic (2855363135287482)⟩, ⟨24959,.quadratic (2855284526793732)⟩, ⟨24960,.quadratic (2855226238218005)⟩, ⟨24961,.quadratic (2855147813659855)⟩, ⟨24962,.quadratic (2855096605919453)⟩, ⟨24963,.quadratic (2855018178604897)⟩, ⟨24964,.quadratic (2855016737479715)⟩, ⟨24965,.quadratic (2854938232841202)⟩, ⟨24966,.quadratic (2854888017926053)⟩, ⟨24967,.quadratic (2854809680703242)⟩, ⟨24968,.quadratic (2854750338616581)⟩, ⟨24969,.quadratic (2854672184894344)⟩, ⟨24970,.quadratic (2854622818666100)⟩, ⟨24971,.quadratic (2854544832881311)⟩, ⟨24972,.quadratic (2854486851203129)⟩, ⟨24973,.quadratic (2854409049977655)⟩, ⟨24974,.quadratic (2854360890904014)⟩, ⟨24975,.quadratic (2854283087437247)⟩, ⟨24976,.quadratic (2854280140481723)⟩, ⟨24977,.quadratic (2854202258917540)⟩, ⟨24978,.quadratic (2854154165238076)⟩, ⟨24979,.quadratic (2854076451979535)⟩, ⟨24980,.quadratic (2854017413192459)⟩, ⟨24981,.quadratic (2853939884463083)⟩, ⟨24982,.quadratic (2853893576994717)⟩, ⟨24983,.quadratic (2853816217402180)⟩, ⟨24984,.quadratic (2853757555300411)⟩, ⟨24985,.quadratic (2853680380315116)⟩, ⟨24986,.quadratic (2853634351321739)⟩, ⟨24987,.quadratic (2853557175418427)⟩, ⟨24988,.quadratic (2853553701554105)⟩, ⟨24989,.quadratic (2853476446622560)⟩, ⟨24990,.quadratic (2853431423053957)⟩, ⟨24991,.quadratic (2853354339330885)⟩, ⟨24992,.quadratic (2853294614451740)⟩, ⟨24993,.quadratic (2853217714070943)⟩, ⟨24994,.quadratic (2853173552132989)⟩, ⟨24995,.quadratic (2853096824190952)⟩, ⟨24996,.quadratic (2853038470115602)⟩, ⟨24997,.quadratic (2852961925797627)⟩, ⟨24998,.quadratic (2852918987314098)⟩, ⟨24999,.quadratic (2852842444916039)⟩, ⟨25000,.quadratic (2852837446870326)⟩, ⟨25001,.quadratic (2852760822880381)⟩, ⟨25002,.quadratic (2852717955133790)⟩, ⟨25003,.quadratic (2852641506078085)⟩, ⟨25004,.quadratic (2852582085839156)⟩, ⟨25005,.quadratic (2852505818489573)⟩, ⟨25006,.quadratic (2852464759163727)⟩, ⟨25007,.quadratic (2852388668702386)⟩, ⟨25008,.quadratic (2852329627730853)⟩, ⟨25009,.quadratic (2852253718761316)⟩, ⟨25010,.quadratic (2852212950911366)⟩, ⟨25011,.quadratic (2852137047410557)⟩, ⟨25012,.quadratic (2852131516004737)⟩, ⟨25013,.quadratic (2852055528590815)⟩, ⟨25014,.quadratic (2852015775322973)⟩, ⟨25015,.quadratic (2851939966830798)⟩, ⟨25016,.quadratic (2851879852850650)⟩, ⟨25017,.quadratic (2851804224579422)⟩, ⟨25018,.quadratic (2851765345346429)⟩, ⟨25019,.quadratic (2851689896939194)⟩, ⟨25020,.quadratic (2851631164094841)⟩, ⟨25021,.quadratic (2851555896074508)⟩, ⟨25022,.quadratic (2851518255630364)⟩, ⟨25023,.quadratic (2851442995945129)⟩, ⟨25024,.quadratic (2851435924283821)⟩, ⟨25025,.quadratic (2851360578393303)⟩, ⟨25026,.quadratic (2851323014191246)⟩, ⟨25027,.quadratic (2851247850091502)⟩, ⟨25028,.quadratic (2851188040350265)⟩, ⟨25029,.quadratic (2851113055221931)⟩, ⟨25030,.quadratic (2851077321995615)⟩, ⟨25031,.quadratic (2851002520108794)⟩, ⟨25032,.quadratic (2850943090767929)⟩, ⟨25033,.quadratic (2850868467204911)⟩, ⟨25034,.quadratic (2850833032893933)⟩, ⟨25035,.quadratic (2850758420094097)⟩, ⟨25036,.quadratic (2850750803862056)⟩, ⟨25037,.quadratic (2850676102128077)⟩, ⟨25038,.quadratic (2850641696535949)⟩, ⟨25039,.quadratic (2850567180834176)⟩, ⟨25040,.quadratic (2850506667413624)⟩, ⟨25041,.quadratic (2850432327788427)⟩, ⟨25042,.quadratic (2850398808533280)⟩, ⟨25043,.quadratic (2850324656677092)⟩, ⟨25044,.quadratic (2850265534240774)⟩, ⟨25045,.quadratic (2850191558513629)⟩, ⟨25046,.quadratic (2850159302118753)⟩, ⟨25047,.quadratic (2850085341078217)⟩, ⟨25048,.quadratic (2850076166082160)⟩, ⟨25049,.quadratic (2850002113408558)⟩, ⟨25050,.quadratic (2849969936282649)⟩, ⟨25051,.quadratic (2849896073402441)⟩, ⟨25052,.quadratic (2849835863854612)⟩, ⟨25053,.quadratic (2849762175511351)⟩, ⟨25054,.quadratic (2849731850956604)⟩, ⟨25055,.quadratic (2849658354587103)⟩, ⟨25056,.quadratic (2849598527244512)⟩, ⟨25057,.quadratic (2849525204841008)⟩, ⟨25058,.quadratic (2849495192184592)⟩, ⟨25059,.quadratic (2849421887610948)⟩, ⟨25060,.quadratic (2849412162735227)⟩, ⟨25061,.quadratic (2849338763999200)⟩, ⟨25062,.quadratic (2849309794380907)⟩, ⟨25063,.quadratic (2849236589745171)⟩, ⟨25064,.quadratic (2849175670129571)⟩, ⟨25065,.quadratic (2849102638541402)⟩, ⟨25066,.quadratic (2849074566630350)⟩, ⟨25067,.quadratic (2849001730375696)⟩, ⟨25068,.quadratic (2848942213221031)⟩, ⟨25069,.quadratic (2848869549937587)⟩, ⟨25070,.quadratic (2848842756924195)⟩, ⟨25071,.quadratic (2848770114758112)⟩, ⟨25072,.quadratic (2848758819964428)⟩, ⟨25073,.quadratic (2848686082158882)⟩, ⟨25074,.quadratic (2848659373685230)⟩, ⟨25075,.quadratic (2848586833306360)⟩, ⟨25076,.quadratic (2848526222159608)⟩, ⟨25077,.quadratic (2848453854309981)⟩, ⟨25078,.quadratic (2848429018170027)⟩, ⟨25079,.quadratic (2848356848996251)⟩, ⟨25080,.quadratic (2848296622196176)⟩, ⟨25081,.quadratic (2848224625747204)⟩, ⟨25082,.quadratic (2848200109654894)⟩, ⟨25083,.quadratic (2848128136348359)⟩, ⟨25084,.quadratic (2848116286819466)⟩, ⟨25085,.quadratic (2848044217204719)⟩, ⟨30405,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21554,.truncation 3⟩, ⟨27672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18019,.truncation 4⟩, ⟨23756,.truncation 2⟩, ⟨24939,.neighbor⟩, ⟨25086,.truncation 2⟩, ⟨31205,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20433,.truncation 3⟩, ⟨21554,.neighbor⟩, ⟨27285,.truncation 1⟩, ⟨27672,.neighbor⟩, ⟨28472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18019,.truncation 4⟩, ⟨23756,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32005,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20432,.truncation 3⟩, ⟨21554,.neighbor⟩, ⟨27285,.truncation 1⟩, ⟨28472,.neighbor⟩, ⟨28617,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18019,.truncation 4⟩, ⟨23756,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32805,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20354,.truncation 3⟩, ⟨21554,.neighbor⟩, ⟨27285,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1395

namespace Stage1396

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18003,.truncation 4⟩, ⟨24927,.truncation 2⟩, ⟨24928,.quadratic (2857170867573024)⟩, ⟨24929,.quadratic (2857091040510435)⟩, ⟨24930,.quadratic (2857034157668612)⟩, ⟨24931,.quadratic (2856954493389709)⟩, ⟨24932,.quadratic (2856896723262550)⟩, ⟨24933,.quadratic (2856817241919814)⟩, ⟨24934,.quadratic (2856761191373182)⟩, ⟨24935,.quadratic (2856681873308769)⟩, ⟨24936,.quadratic (2856625448324582)⟩, ⟨24937,.quadratic (2856546314048496)⟩, ⟨24938,.quadratic (2856491442959286)⟩, ⟨24939,.quadratic (2856412303964475)⟩, ⟨24940,.quadratic (2856413397450510)⟩, ⟨24941,.quadratic (2856334182042085)⟩, ⟨24942,.quadratic (2856279372718851)⟩, ⟨24943,.quadratic (2856200321440648)⟩, ⟨24944,.quadratic (2856142855052802)⟩, ⟨24945,.quadratic (2856063987667858)⟩, ⟨24946,.quadratic (2856010938710183)⟩, ⟨24947,.quadratic (2855932236612435)⟩, ⟨24948,.quadratic (2855875145784667)⟩, ⟨24949,.quadratic (2855796627682731)⟩, ⟨24950,.quadratic (2855743845765091)⟩, ⟨24951,.quadratic (2855665324158736)⟩, ⟨24952,.quadratic (2855665906005193)⟩, ⟨24953,.quadratic (2855587308084755)⟩, ⟨24954,.quadratic (2855535512316012)⟩, ⟨24955,.quadratic (2855457080459354)⟩, ⟨24956,.quadratic (2855398943289459)⟩, ⟨24957,.quadratic (2855320695367509)⟩, ⟨24958,.quadratic (2855269744539549)⟩, ⟨24959,.quadratic (2855191663175291)⟩, ⟨24960,.quadratic (2855134882462487)⟩, ⟨24961,.quadratic (2855056985839560)⟩, ⟨24962,.quadratic (2855007233611584)⟩, ⟨24963,.quadratic (2854929334423701)⟩, ⟨24964,.quadratic (2854928421268364)⟩, ⟨24965,.quadratic (2854850445128404)⟩, ⟨24966,.quadratic (2854800758690046)⟩, ⟨24967,.quadratic (2854722949749979)⟩, ⟨24968,.quadratic (2854665119788634)⟩, ⟨24969,.quadratic (2854587495205404)⟩, ⟨24970,.quadratic (2854539588724834)⟩, ⟨24971,.quadratic (2854462132081164)⟩, ⟨24972,.quadratic (2854404679345848)⟩, ⟨24973,.quadratic (2854327407613466)⟩, ⟨24974,.quadratic (2854279777838334)⟩, ⟨24975,.quadratic (2854202503673285)⟩, ⟨24976,.quadratic (2854201073000024)⟩, ⟨24977,.quadratic (2854123721397188)⟩, ⟨24978,.quadratic (2854077088147914)⟩, ⟨24979,.quadratic (2853999905393804)⟩, ⟨24980,.quadratic (2853941396729809)⟩, ⟨24981,.quadratic (2853864398315948)⟩, ⟨24982,.quadratic (2853818621294424)⟩, ⟨24983,.quadratic (2853741792793200)⟩, ⟨24984,.quadratic (2853684651793510)⟩, ⟨24985,.quadratic (2853608008051411)⟩, ⟨24986,.quadratic (2853563445886145)⟩, ⟨24987,.quadratic (2853486802491920)⟩, ⟨24988,.quadratic (2853483860673780)⟩, ⟨24989,.quadratic (2853407137839127)⟩, ⟨24990,.quadratic (2853362646711561)⟩, ⟨24991,.quadratic (2853286096256280)⟩, ⟨24992,.quadratic (2853227896913688)⟩, ⟨24993,.quadratic (2853151529489250)⟩, ⟨24994,.quadratic (2853108838950921)⟩, ⟨24995,.quadratic (2853032645538488)⟩, ⟨24996,.quadratic (2852974825486135)⟩, ⟨24997,.quadratic (2852898815090774)⟩, ⟨24998,.quadratic (2852856410643270)⟩, ⟨24999,.quadratic (2852780403274749)⟩, ⟨25000,.quadratic (2852776935461246)⟩, ⟨25001,.quadratic (2852700846309787)⟩, ⟨25002,.quadratic (2852659454798385)⟩, ⟨25003,.quadratic (2852583542095280)⟩, ⟨25004,.quadratic (2852524657503011)⟩, ⟨25005,.quadratic (2852448926127183)⟩, ⟨25006,.quadratic (2852408402854387)⟩, ⟨25007,.quadratic (2852332849043112)⟩, ⟨25008,.quadratic (2852275342754578)⟩, ⟨25009,.quadratic (2852199970499294)⟩, ⟨25010,.quadratic (2852160681728284)⟩, ⟨25011,.quadratic (2852085315757013)⟩, ⟨25012,.quadratic (2852080321110602)⟩, ⟨25013,.quadratic (2852004870929471)⟩, ⟨25014,.quadratic (2851965654860634)⟩, ⟨25015,.quadratic (2851890383949914)⟩, ⟨25016,.quadratic (2851831808126124)⟩, ⟨25017,.quadratic (2851756717682891)⟩, ⟨25018,.quadratic (2851719320187386)⟩, ⟨25019,.quadratic (2851644410278051)⟩, ⟨25020,.quadratic (2851586215227360)⟩, ⟨25021,.quadratic (2851511485567461)⟩, ⟨25022,.quadratic (2851474383380560)⟩, ⟨25023,.quadratic (2851399662403243)⟩, ⟨25024,.quadratic (2851394132536742)⟩, ⟨25025,.quadratic (2851319325416605)⟩, ⟨25026,.quadratic (2851283250416638)⟩, ⟨25027,.quadratic (2851208626005057)⟩, ⟨25028,.quadratic (2851149355145420)⟩, ⟨25029,.quadratic (2851074909166896)⟩, ⟨25030,.quadratic (2851039715495910)⟩, ⟨25031,.quadratic (2850965453496771)⟩, ⟨25032,.quadratic (2850907570135045)⟩, ⟨25033,.quadratic (2850833486536012)⟩, ⟨25034,.quadratic (2850799542836402)⟩, ⟨25035,.quadratic (2850725471263411)⟩, ⟨25036,.quadratic (2850718395367289)⟩, ⟨25037,.quadratic (2850644234494626)⟩, ⟨25038,.quadratic (2850610370256359)⟩, ⟨25039,.quadratic (2850536396187726)⟩, ⟨25040,.quadratic (2850477433587551)⟩, ⟨25041,.quadratic (2850403636075185)⟩, ⟨25042,.quadratic (2850371616061287)⟩, ⟨25043,.quadratic (2850298007168989)⟩, ⟨25044,.quadratic (2850239426889867)⟩, ⟨25045,.quadratic (2850165993874997)⟩, ⟨25046,.quadratic (2850134280181391)⟩, ⟨25047,.quadratic (2850060862777123)⟩, ⟨25048,.quadratic (2850053243833979)⟩, ⟨25049,.quadratic (2849979734810700)⟩, ⟨25050,.quadratic (2849949061523184)⟩, ⟨25051,.quadratic (2849875743681066)⟩, ⟨25052,.quadratic (2849816078537707)⟩, ⟨25053,.quadratic (2849742935107637)⟩, ⟨25054,.quadratic (2849713155482503)⟩, ⟨25055,.quadratic (2849640204427037)⟩, ⟨25056,.quadratic (2849581938232365)⟩, ⟨25057,.quadratic (2849509161925033)⟩, ⟨25058,.quadratic (2849480656869534)⟩, ⟨25059,.quadratic (2849407898989658)⟩, ⟨25060,.quadratic (2849398720326065)⟩, ⟨25061,.quadratic (2849325868763271)⟩, ⟨25062,.quadratic (2849297445915745)⟩, ⟨25063,.quadratic (2849224788894993)⟩, ⟨25064,.quadratic (2849165435739600)⟩, ⟨25065,.quadratic (2849092952647497)⟩, ⟨25066,.quadratic (2849066390616635)⟩, ⟨25067,.quadratic (2848994103951106)⟩, ⟨25068,.quadratic (2848935135517727)⟩, ⟨25069,.quadratic (2848863022366671)⟩, ⟨25070,.quadratic (2848836779285392)⟩, ⟨25071,.quadratic (2848764687343348)⟩, ⟨25072,.quadratic (2848754964208737)⟩, ⟨25073,.quadratic (2848682778023841)⟩, ⟨25074,.quadratic (2848657584997459)⟩, ⟨25075,.quadratic (2848585596113779)⟩, ⟨25076,.quadratic (2848525535269685)⟩, ⟨25077,.quadratic (2848453719854276)⟩, ⟨30401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21542,.truncation 3⟩, ⟨27664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18003,.truncation 4⟩, ⟨23744,.truncation 2⟩, ⟨24927,.neighbor⟩, ⟨25077,.truncation 2⟩, ⟨31201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20418,.truncation 3⟩, ⟨21542,.neighbor⟩, ⟨27277,.truncation 1⟩, ⟨27664,.neighbor⟩, ⟨28464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18002,.truncation 4⟩, ⟨23744,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20416,.truncation 3⟩, ⟨21542,.neighbor⟩, ⟨27277,.truncation 1⟩, ⟨28464,.neighbor⟩, ⟨28610,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18001,.truncation 4⟩, ⟨23744,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32801,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20338,.truncation 3⟩, ⟨21542,.neighbor⟩, ⟨27277,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1396

private def plans : List Plan := [⟨Stage1395.overrides,Stage1395.pieces⟩, ⟨Stage1396.overrides,Stage1396.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1396 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3533 (ordinaryHeadBands% 3533,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1394 Rebate800OrdinaryScanReads1392To1394.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1394<headSlot k) (high : headSlot k≤1396) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1395 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1396 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1395=3533 by decide +kernel] at lower
  rw [show firstHeadScore 1396=3537 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3533≤k := lower.trans starts
  have beforeEnd : k<3545 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1394 1396
    Rebate800OrdinaryScanReads1392To1394.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1394To1396

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1396To1398

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1397

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17985,.truncation 4⟩, ⟨24915,.truncation 2⟩, ⟨24916,.quadratic (2857820833505377)⟩, ⟨24917,.quadratic (2857740919543945)⟩, ⟨24918,.quadratic (2857682497259760)⟩, ⟨24919,.quadratic (2857602744048967)⟩, ⟨24920,.quadratic (2857546159897258)⟩, ⟨24921,.quadratic (2857466590162810)⟩, ⟨24922,.quadratic (2857408995909870)⟩, ⟨24923,.quadratic (2857329587911047)⟩, ⟨24924,.quadratic (2857274344910557)⟩, ⟨24925,.quadratic (2857195121152890)⟩, ⟨24926,.quadratic (2857138698424341)⟩, ⟨24927,.quadratic (2857059468697790)⟩, ⟨24928,.quadratic (2857062564648552)⟩, ⟨24929,.quadratic (2856983259382771)⟩, ⟨24930,.quadratic (2856926898292297)⟩, ⟨24931,.quadratic (2856847755723158)⟩, ⟨24932,.quadratic (2856791478192577)⟩, ⟨24933,.quadratic (2856712519640201)⟩, ⟨24934,.quadratic (2856657909738225)⟩, ⟨24935,.quadratic (2856579114806645)⟩, ⟨24936,.quadratic (2856523212870384)⟩, ⟨24937,.quadratic (2856444602419019)⟩, ⟨24938,.quadratic (2856390254971028)⟩, ⟨24939,.quadratic (2856311639829825)⟩, ⟨24940,.quadratic (2856314230822032)⟩, ⟨24941,.quadratic (2856235540237144)⟩, ⟨24942,.quadratic (2856182177515748)⟩, ⟨24943,.quadratic (2856103651696391)⟩, ⟨24944,.quadratic (2856046710512305)⟩, ⟨24945,.quadratic (2855968369014992)⟩, ⟨24946,.quadratic (2855915846136013)⟩, ⟨24947,.quadratic (2855837669985960)⟩, ⟨24948,.quadratic (2855782081529004)⟩, ⟨24949,.quadratic (2855704090235232)⟩, ⟨24950,.quadratic (2855652756734942)⟩, ⟨24951,.quadratic (2855574762070826)⟩, ⟨24952,.quadratic (2855575870662868)⟩, ⟨24953,.quadratic (2855497799907071)⟩, ⟨24954,.quadratic (2855446531306762)⟩, ⟨24955,.quadratic (2855368626512627)⟩, ⟨24956,.quadratic (2855311996101565)⟩, ⟨24957,.quadratic (2855234276142092)⟩, ⟨24958,.quadratic (2855184779889200)⟩, ⟨24959,.quadratic (2855107226611932)⟩, ⟨24960,.quadratic (2855050973692901)⟩, ⟨24961,.quadratic (2854973605503190)⟩, ⟨24962,.quadratic (2854924381646151)⟩, ⟨24963,.quadratic (2854847010600139)⟩, ⟨24964,.quadratic (2854847608231385)⟩, ⟨24965,.quadratic (2854770160970016)⟩, ⟨24966,.quadratic (2854721932980936)⟩, ⟨24967,.quadratic (2854644653042681)⟩, ⟨24968,.quadratic (2854587351976395)⟩, ⟨24969,.quadratic (2854510256658460)⟩, ⟨24970,.quadratic (2854462879334504)⟩, ⟨24971,.quadratic (2854385952116734)⟩, ⟨24972,.quadratic (2854330014620474)⟩, ⟨24973,.quadratic (2854253272778548)⟩, ⟨24974,.quadratic (2854207102501320)⟩, ⟨24975,.quadratic (2854130359186703)⟩, ⟨24976,.quadratic (2854129458966662)⟩, ⟨24977,.quadratic (2854052637996914)⟩, ⟨24978,.quadratic (2854006535552326)⟩, ⟨24979,.quadratic (2853929884190292)⟩, ⟨24980,.quadratic (2853872895688361)⟩, ⟨24981,.quadratic (2853796428753198)⟩, ⟨24982,.quadratic (2853752117782118)⟩, ⟨24983,.quadratic (2853675822060867)⟩, ⟨24984,.quadratic (2853619213340287)⟩, ⟨24985,.quadratic (2853543101866269)⟩, ⟨24986,.quadratic (2853499072210108)⟩, ⟨24987,.quadratic (2853422962258624)⟩, ⟨24988,.quadratic (2853421545206024)⟩, ⟨24989,.quadratic (2853345355635031)⟩, ⟨24990,.quadratic (2853302335043114)⟩, ⟨24991,.quadratic (2853226319279637)⟩, ⟨24992,.quadratic (2853168654046424)⟩, ⟨24993,.quadratic (2853092820758493)⟩, ⟨24994,.quadratic (2853050664529041)⟩, ⟨24995,.quadratic (2852975006289509)⟩, ⟨24996,.quadratic (2852918715571473)⟩, ⟨24997,.quadratic (2852843240370230)⟩, ⟨24998,.quadratic (2852802311415035)⟩, ⟨24999,.quadratic (2852726840378664)⟩, ⟨25000,.quadratic (2852723908277293)⟩, ⟨25001,.quadratic (2852648355173182)⟩, ⟨25002,.quadratic (2852607499677193)⟩, ⟨25003,.quadratic (2852532123391708)⟩, ⟨25004,.quadratic (2852474771983662)⟩, ⟨25005,.quadratic (2852399577061251)⟩, ⟨25006,.quadratic (2852360531558203)⟩, ⟨25007,.quadratic (2852285515002597)⟩, ⟨25008,.quadratic (2852228545262185)⟩, ⟨25009,.quadratic (2852153710160113)⟩, ⟨25010,.quadratic (2852114958387259)⟩, ⟨25011,.quadratic (2852040129800806)⟩, ⟨25012,.quadratic (2852036672049669)⟩, ⟨25013,.quadratic (2851961759546113)⟩, ⟨25014,.quadratic (2851924023973174)⟩, ⟨25015,.quadratic (2851849291512608)⟩, ⟨25016,.quadratic (2851791253272956)⟩, ⟨25017,.quadratic (2851716700870013)⟩, ⟨25018,.quadratic (2851679841521896)⟩, ⟨25019,.quadratic (2851605470167738)⟩, ⟨25020,.quadratic (2851548815637834)⟩, ⟨25021,.quadratic (2851474624572114)⟩, ⟨25022,.quadratic (2851439010539063)⟩, ⟨25023,.quadratic (2851364829142587)⟩, ⟨25024,.quadratic (2851359838232066)⟩, ⟨25025,.quadratic (2851285570447763)⟩, ⟨25026,.quadratic (2851250035294147)⟩, ⟨25027,.quadratic (2851175950991811)⟩, ⟨25028,.quadratic (2851118225196586)⟩, ⟨25029,.quadratic (2851044319492865)⟩, ⟨25030,.quadratic (2851010615474803)⟩, ⟨25031,.quadratic (2850936894905652)⟩, ⟨25032,.quadratic (2850879552234209)⟩, ⟨25033,.quadratic (2850806009807726)⟩, ⟨25034,.quadratic (2850772607592578)⟩, ⟨25035,.quadratic (2850699077899293)⟩, ⟨25036,.quadratic (2850693552006183)⟩, ⟨25037,.quadratic (2850619933247591)⟩, ⟨25038,.quadratic (2850587567241073)⟩, ⟨25039,.quadratic (2850514136531518)⟩, ⟨25040,.quadratic (2850455716494737)⟩, ⟨25041,.quadratic (2850382461894101)⟩, ⟨25042,.quadratic (2850350984803044)⟩, ⟨25043,.quadratic (2850277919822579)⟩, ⟨25044,.quadratic (2850220894927486)⟩, ⟨25045,.quadratic (2850148006133978)⟩, ⟨25046,.quadratic (2850117795748635)⟩, ⟨25047,.quadratic (2850044923538876)⟩, ⟨25048,.quadratic (2850037849166342)⟩, ⟨25049,.quadratic (2849964885495992)⟩, ⟨25050,.quadratic (2849934757404793)⟩, ⟨25051,.quadratic (2849861985049930)⟩, ⟨25052,.quadratic (2849803880141727)⟩, ⟨25053,.quadratic (2849731283175666)⟩, ⟨25054,.quadratic (2849703010365454)⟩, ⟨25055,.quadratic (2849630606599897)⟩, ⟨25056,.quadratic (2849572887254114)⟩, ⟨25057,.quadratic (2849500658771890)⟩, ⟨25058,.quadratic (2849472701182977)⟩, ⟨25059,.quadratic (2849400491802837)⟩, ⟨25060,.quadratic (2849392879032396)⟩, ⟨25061,.quadratic (2849320576893271)⟩, ⟨25062,.quadratic (2849293663854247)⟩, ⟨25063,.quadratic (2849221556804489)⟩, ⟨25064,.quadratic (2849162752584441)⟩, ⟨25065,.quadratic (2849090820313499)⟩, ⟨25066,.quadratic (2849064808712402)⟩, ⟨25067,.quadratic (2848993072506451)⟩, ⟨30397,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21528,.truncation 3⟩, ⟨27656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17985,.truncation 4⟩, ⟨23732,.truncation 2⟩, ⟨24915,.neighbor⟩, ⟨25067,.truncation 2⟩, ⟨31197,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20402,.truncation 3⟩, ⟨21528,.neighbor⟩, ⟨27269,.truncation 1⟩, ⟨27656,.neighbor⟩, ⟨28456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17985,.truncation 4⟩, ⟨23732,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31997,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20400,.truncation 3⟩, ⟨21528,.neighbor⟩, ⟨27269,.truncation 1⟩, ⟨28456,.neighbor⟩, ⟨28606,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17985,.truncation 4⟩, ⟨23732,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32797,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20322,.truncation 3⟩, ⟨20323,.neighbor⟩, ⟨20324,.truncation 3⟩, ⟨20325,.neighbor⟩, ⟨20326,.truncation 3⟩, ⟨20327,.neighbor⟩, ⟨20329,.truncation 3⟩, ⟨20330,.neighbor⟩, ⟨20331,.truncation 3⟩, ⟨20332,.neighbor⟩, ⟨20334,.truncation 3⟩, ⟨20335,.neighbor⟩, ⟨20336,.truncation 3⟩, ⟨21528,.neighbor⟩, ⟨27269,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1397

namespace Stage1398

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17967,.truncation 4⟩, ⟨24903,.truncation 2⟩, ⟨24904,.quadratic (2858469957423925)⟩, ⟨24905,.quadratic (2858389955922991)⟩, ⟨24906,.quadratic (2858330003192283)⟩, ⟨24907,.quadratic (2858250160253035)⟩, ⟨24908,.quadratic (2858194751652207)⟩, ⟨24909,.quadratic (2858115093184581)⟩, ⟨24910,.quadratic (2858055964416737)⟩, ⟨24911,.quadratic (2857976465847812)⟩, ⟨24912,.quadratic (2857922394573081)⟩, ⟨24913,.quadratic (2857843080720000)⟩, ⟨24914,.quadratic (2857785113848279)⟩, ⟨24915,.quadratic (2857705794414702)⟩, ⟨24916,.quadratic (2857710879606023)⟩, ⟨24917,.quadratic (2857631485982030)⟩, ⟨24918,.quadratic (2857573584241193)⟩, ⟨24919,.quadratic (2857494351591873)⟩, ⟨24920,.quadratic (2857439254366962)⟩, ⟨24921,.quadratic (2857360205838518)⟩, ⟨24922,.quadratic (2857304047894452)⟩, ⟨24923,.quadratic (2857225161497461)⟩, ⟨24924,.quadratic (2857170439859737)⟩, ⟨24925,.quadratic (2857091738198283)⟩, ⟨24926,.quadratic (2857035837457520)⟩, ⟨24927,.quadratic (2856957129766407)⟩, ⟨24928,.quadratic (2856961717628829)⟩, ⟨24929,.quadratic (2856882935554746)⟩, ⟨24930,.quadratic (2856828014486248)⟩, ⟨24931,.quadratic (2856749395491741)⟩, ⟨24932,.quadratic (2856693641406767)⟩, ⟨24933,.quadratic (2856615206967663)⟩, ⟨24934,.quadratic (2856561121252645)⟩, ⟨24935,.quadratic (2856482850627416)⟩, ⟨24936,.quadratic (2856428445496327)⟩, ⟨24937,.quadratic (2856350360316152)⟩, ⟨24938,.quadratic (2856297458897544)⟩, ⟨24939,.quadratic (2856219369533376)⟩, ⟨24940,.quadratic (2856222485911779)⟩, ⟨24941,.quadratic (2856144321414998)⟩, ⟨24942,.quadratic (2856091484668104)⟩, ⟨24943,.quadratic (2856013484767030)⟩, ⟨24944,.quadratic (2855958044814380)⟩, ⟨24945,.quadratic (2855880230007352)⟩, ⟨24946,.quadratic (2855829154405996)⟩, ⟨24947,.quadratic (2855751505130964)⟩, ⟨24948,.quadratic (2855696443424079)⟩, ⟨24949,.quadratic (2855618979322412)⟩, ⟨24950,.quadratic (2855568173101836)⟩, ⟨24951,.quadratic (2855490705461149)⟩, ⟨24952,.quadratic (2855493319530217)⟩, ⟨24953,.quadratic (2855415776671539)⟩, ⟨24954,.quadratic (2855365961494055)⟩, ⟨24955,.quadratic (2855288584645877)⟩, ⟨24956,.quadratic (2855232481802613)⟩, ⟨24957,.quadratic (2855155290016627)⟩, ⟨24958,.quadratic (2855106321889163)⟩, ⟨24959,.quadratic (2855029296615247)⟩, ⟨24960,.quadratic (2854974553325669)⟩, ⟨24961,.quadratic (2854897713787321)⟩, ⟨24962,.quadratic (2854849947188057)⟩, ⟨24963,.quadratic (2854773105267537)⟩, ⟨24964,.quadratic (2854774231866145)⟩, ⟨24965,.quadratic (2854697313799505)⟩, ⟨24966,.quadratic (2854649615086787)⟩, ⟨24967,.quadratic (2854572864920220)⟩, ⟨24968,.quadratic (2854517078309316)⟩, ⟨24969,.quadratic (2854440513198650)⟩, ⟨24970,.quadratic (2854394594679818)⟩, ⟨24971,.quadratic (2854318198612118)⟩, ⟨24972,.quadratic (2854262791747843)⟩, ⟨24973,.quadratic (2854186580773835)⟩, ⟨24974,.quadratic (2854140941580498)⟩, ⟨24975,.quadratic (2854064729928830)⟩, ⟨24976,.quadratic (2854065348986824)⟩, ⟨24977,.quadratic (2853989059666673)⟩, ⟨24978,.quadratic (2853944422285377)⟩, ⟨24979,.quadratic (2853868303877685)⟩, ⟨24980,.quadratic (2853811848005301)⟩, ⟨24981,.quadratic (2853735913644936)⟩, ⟨24982,.quadratic (2853692135379460)⟩, ⟨24983,.quadratic (2853616373263367)⟩, ⟨24984,.quadratic (2853561288274873)⟩, ⟨24985,.quadratic (2853485710277933)⟩, ⟨24986,.quadratic (2853443150371341)⟩, ⟨24987,.quadratic (2853367575254366)⟩, ⟨24988,.quadratic (2853366692538402)⟩, ⟨24989,.quadratic (2853291037458965)⟩, ⟨24990,.quadratic (2853248551496616)⟩, ⟨24991,.quadratic (2853173070886233)⟩, ⟨24992,.quadratic (2853116933929608)⟩, ⟨24993,.quadratic (2853041635909202)⟩, ⟨24994,.quadratic (2853000954072692)⟩, ⟨24995,.quadratic (2852925831932998)⟩, ⟨24996,.quadratic (2852870076557808)⟩, ⟨24997,.quadratic (2852795137143726)⟩, ⟨24998,.quadratic (2852754743960885)⟩, ⟨24999,.quadratic (2852679809069482)⟩, ⟨25000,.quadratic (2852678408815704)⟩, ⟨25001,.quadratic (2852603392085902)⟩, ⟨25002,.quadratic (2852564013096367)⟩, ⟨25003,.quadratic (2852489173870061)⟩, ⟨25004,.quadratic (2852432358881005)⟩, ⟨25005,.quadratic (2852357700961699)⟩, ⟨25006,.quadratic (2852319192283059)⟩, ⟨25007,.quadratic (2852244713065265)⟩, ⟨25008,.quadratic (2852189278882094)⟩, ⟨25009,.quadratic (2852114981138252)⟩, ⟨25010,.quadratic (2852077708686935)⟩, ⟨25011,.quadratic (2852003418397749)⟩, ⟨25012,.quadratic (2852000498091741)⟩, ⟨25013,.quadratic (2851926123452887)⟩, ⟨25014,.quadratic (2851888926053655)⟩, ⟨25015,.quadratic (2851814732041871)⟩, ⟨25016,.quadratic (2851758233265451)⟩, ⟨25017,.quadratic (2851684219642355)⟩, ⟨25018,.quadratic (2851648847666589)⟩, ⟨25019,.quadratic (2851575016114094)⟩, ⟨25020,.quadratic (2851518900762793)⟩, ⟨25021,.quadratic (2851445249343019)⟩, ⟨25022,.quadratic (2851410175271693)⟩, ⟨25023,.quadratic (2851336534187642)⟩, ⟨25024,.quadratic (2851333087559808)⟩, ⟨25025,.quadratic (2851259360360833)⟩, ⟨25026,.quadratic (2851225313918949)⟩, ⟨25027,.quadratic (2851151771292227)⟩, ⟨25028,.quadratic (2851094586510483)⟩, ⟨25029,.quadratic (2851021221980752)⟩, ⟨25030,.quadratic (2850988059519513)⟩, ⟨25031,.quadratic (2850914881224916)⟩, ⟨25032,.quadratic (2850859087822980)⟩, ⟨25033,.quadratic (2850786087709776)⟩, ⟨25034,.quadratic (2850754182867819)⟩, ⟨25035,.quadratic (2850681196808104)⟩, ⟨25036,.quadratic (2850676213953552)⟩, ⟨25037,.quadratic (2850603138676610)⟩, ⟨25038,.quadratic (2850571316147310)⟩, ⟨25039,.quadratic (2850498429506225)⟩, ⟨25040,.quadratic (2850441563876693)⟩, ⟨25041,.quadratic (2850368853936164)⟩, ⟨25042,.quadratic (2850338879336283)⟩, ⟨25043,.quadratic (2850266359722609)⟩, ⟨25044,.quadratic (2850209879633600)⟩, ⟨25045,.quadratic (2850137536560197)⟩, ⟨25046,.quadratic (2850107871672031)⟩, ⟨25047,.quadratic (2850035545545194)⟩, ⟨25048,.quadratic (2850030030897396)⟩, ⟨25049,.quadratic (2849957614341687)⟩, ⟨25050,.quadratic (2849928992674862)⟩, ⟨25051,.quadratic (2849856768492333)⟩, ⟨25052,.quadratic (2849799211016604)⟩, ⟨25053,.quadratic (2849727162801267)⟩, ⟨25054,.quadratic (2849699438471150)⟩, ⟨25055,.quadratic (2849627583586614)⟩, ⟨25056,.quadratic (2849571429198041)⟩, ⟨25057,.quadratic (2849499750826646)⟩, ⟨30393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21513,.truncation 3⟩, ⟨27648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17967,.truncation 4⟩, ⟨23720,.truncation 2⟩, ⟨24903,.neighbor⟩, ⟨25057,.truncation 2⟩, ⟨31193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20386,.truncation 3⟩, ⟨21513,.neighbor⟩, ⟨27261,.truncation 1⟩, ⟨27648,.neighbor⟩, ⟨28448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17967,.truncation 4⟩, ⟨23720,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20384,.truncation 3⟩, ⟨21513,.neighbor⟩, ⟨27261,.truncation 1⟩, ⟨28448,.neighbor⟩, ⟨28600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17966,.truncation 4⟩, ⟨23720,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32793,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20312,.truncation 3⟩, ⟨20313,.neighbor⟩, ⟨20315,.truncation 3⟩, ⟨20316,.neighbor⟩, ⟨20318,.truncation 3⟩, ⟨20319,.neighbor⟩, ⟨20320,.truncation 3⟩, ⟨21513,.neighbor⟩, ⟨27261,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1398

private def plans : List Plan := [⟨Stage1397.overrides,Stage1397.pieces⟩, ⟨Stage1398.overrides,Stage1398.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1398 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3541 (ordinaryHeadBands% 3541,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1396 Rebate800OrdinaryScanReads1394To1396.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1396<headSlot k) (high : headSlot k≤1398) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1397 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1398 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1397=3541 by decide +kernel] at lower
  rw [show firstHeadScore 1398=3545 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3541≤k := lower.trans starts
  have beforeEnd : k<3553 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1396 1398
    Rebate800OrdinaryScanReads1394To1396.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1396To1398

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1398To1400

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1399

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17951,.truncation 4⟩, ⟨24891,.truncation 2⟩, ⟨24892,.quadratic (2859118225621443)⟩, ⟨24893,.quadratic (2859038138585506)⟩, ⟨24894,.quadratic (2858976668770331)⟩, ⟨24895,.quadratic (2858896738058524)⟩, ⟨24896,.quadratic (2858842497347667)⟩, ⟨24897,.quadratic (2858762751994165)⟩, ⟨24898,.quadratic (2858702098056937)⟩, ⟨24899,.quadratic (2858622510174720)⟩, ⟨24900,.quadratic (2858569602998815)⟩, ⟨24901,.quadratic (2858490200851547)⟩, ⟨24902,.quadratic (2858430709165748)⟩, ⟨24903,.quadratic (2858351299092356)⟩, ⟨24904,.quadratic (2858358360626537)⟩, ⟨24905,.quadratic (2858278877795026)⟩, ⟨24906,.quadratic (2858219444082939)⟩, ⟨24907,.quadratic (2858140120320494)⟩, ⟨24908,.quadratic (2858086193105724)⟩, ⟨24909,.quadratic (2858007054355750)⟩, ⟨24910,.quadratic (2857949357261667)⟩, ⟨24911,.quadratic (2857870379112529)⟩, ⟨24912,.quadratic (2857816827817532)⟩, ⟨24913,.quadratic (2857738034494796)⟩, ⟨24914,.quadratic (2857680588175306)⟩, ⟨24915,.quadratic (2857601789372068)⟩, ⟨24916,.quadratic (2857608360589915)⟩, ⟨24917,.quadratic (2857529488470722)⟩, ⟨24918,.quadratic (2857473022242471)⟩, ⟨24919,.quadratic (2857394311519493)⟩, ⟨24920,.quadratic (2857339736067781)⟩, ⟨24921,.quadratic (2857261210036105)⟩, ⟨24922,.quadratic (2857205574492990)⟩, ⟨24923,.quadratic (2857127210572790)⟩, ⟨24924,.quadratic (2857073980149836)⟩, ⟨24925,.quadratic (2856995801967970)⟩, ⟨24926,.quadratic (2856941340759383)⟩, ⟨24927,.quadratic (2856863157094293)⟩, ⟨24928,.quadratic (2856868268799841)⟩, ⟨24929,.quadratic (2856790011285927)⟩, ⟨24930,.quadratic (2856735614871815)⟩, ⟨24931,.quadratic (2856657520501680)⟩, ⟨24932,.quadratic (2856603262307078)⟩, ⟨24933,.quadratic (2856525353339007)⟩, ⟨24934,.quadratic (2856472712510786)⟩, ⟨24935,.quadratic (2856394967632658)⟩, ⟨24936,.quadratic (2856341087851126)⟩, ⟨24937,.quadratic (2856263528641580)⟩, ⟨24938,.quadratic (2856211153099185)⟩, ⟨24939,.quadratic (2856133589586783)⟩, ⟨24940,.quadratic (2856138206101187)⟩, ⟨24941,.quadratic (2856060568322033)⟩, ⟨24942,.quadratic (2856009177925190)⟩, ⟨24943,.quadratic (2855931704859642)⟩, ⟨24944,.quadratic (2855876791481615)⟩, ⟨24945,.quadratic (2855799503801579)⟩, ⟨24946,.quadratic (2855748955374369)⟩, ⟨24947,.quadratic (2855671832982551)⟩, ⟨24948,.quadratic (2855618275423739)⟩, ⟨24949,.quadratic (2855541338959958)⟩, ⟨24950,.quadratic (2855491984873087)⟩, ⟨24951,.quadratic (2855415045039720)⟩, ⟨24952,.quadratic (2855418186629305)⟩, ⟨24953,.quadratic (2855341171717555)⟩, ⟨24954,.quadratic (2855291884524316)⟩, ⟨24955,.quadratic (2855215035803461)⟩, ⟨24956,.quadratic (2855160441554831)⟩, ⟨24957,.quadratic (2855083778349874)⟩, ⟨24958,.quadratic (2855036266552149)⟩, ⟨24959,.quadratic (2854959770748427)⟩, ⟨24960,.quadratic (2854905556755038)⟩, ⟨24961,.quadratic (2854829246727780)⟩, ⟨24962,.quadratic (2854782009761178)⟩, ⟨24963,.quadratic (2854705697911809)⟩, ⟨24964,.quadratic (2854708338033340)⟩, ⟨24965,.quadratic (2854631950407925)⟩, ⟨24966,.quadratic (2854585709731337)⟩, ⟨24967,.quadratic (2854509490984716)⟩, ⟨24968,.quadratic (2854454235238191)⟩, ⟨24969,.quadratic (2854378201166046)⟩, ⟨24970,.quadratic (2854332813798941)⟩, ⟨24971,.quadratic (2854256949568689)⟩, ⟨24972,.quadratic (2854203061218005)⟩, ⟨24973,.quadratic (2854127382199653)⟩, ⟨24974,.quadratic (2854083207213129)⟩, ⟨24975,.quadratic (2854007528677761)⟩, ⟨24976,.quadratic (2854008680451306)⟩, ⟨24977,.quadratic (2853932923918933)⟩, ⟨24978,.quadratic (2853888819514936)⟩, ⟨24979,.quadratic (2853813234855295)⟩, ⟨24980,.quadratic (2853758301824872)⟩, ⟨24981,.quadratic (2853682901296009)⟩, ⟨24982,.quadratic (2853640592044228)⟩, ⟨24983,.quadratic (2853565364742524)⟩, ⟨24984,.quadratic (2853510814155591)⟩, ⟨24985,.quadratic (2853435770723343)⟩, ⟨24986,.quadratic (2853393745408670)⟩, ⟨24987,.quadratic (2853318705213583)⟩, ⟨24988,.quadratic (2853319349285339)⟩, ⟨24989,.quadratic (2853244229214016)⟩, ⟨24990,.quadratic (2853203216342939)⟩, ⟨24991,.quadratic (2853128271560060)⟩, ⟨24992,.quadratic (2853072669736457)⟩, ⟨24993,.quadratic (2852997907424448)⟩, ⟨24994,.quadratic (2852957761160562)⟩, ⟨24995,.quadratic (2852883174970376)⟩, ⟨24996,.quadratic (2852828950190461)⟩, ⟨24997,.quadratic (2852754547001011)⟩, ⟨24998,.quadratic (2852715629090808)⟩, ⟨24999,.quadratic (2852641231211427)⟩, ⟨25000,.quadratic (2852640367168248)⟩, ⟨25001,.quadratic (2852565887122993)⟩, ⟨25002,.quadratic (2852527044848783)⟩, ⟨25003,.quadratic (2852452742808221)⟩, ⟨25004,.quadratic (2852397462111307)⟩, ⟨25005,.quadratic (2852323341375202)⟩, ⟨25006,.quadratic (2852286310982052)⟩, ⟨25007,.quadratic (2852212369955067)⟩, ⟨25008,.quadratic (2852157473291484)⟩, ⟨25009,.quadratic (2852083713597856)⟩, ⟨25010,.quadratic (2852046979610322)⟩, ⟨25011,.quadratic (2851973227990930)⟩, ⟨25012,.quadratic (2851971846240992)⟩, ⟨25013,.quadratic (2851898010691313)⟩, ⟨25014,.quadratic (2851862299709863)⟩, ⟨25015,.quadratic (2851788645702043)⟩, ⟨25016,.quadratic (2851732686457031)⟩, ⟨25017,.quadratic (2851659212789746)⟩, ⟨25018,.quadratic (2851624380906144)⟩, ⟨25019,.quadratic (2851551089911798)⟩, ⟨25020,.quadratic (2851496518032820)⟩, ⟨25021,.quadratic (2851423407199616)⟩, ⟨25022,.quadratic (2851389820842909)⟩, ⟨25023,.quadratic (2851316721827990)⟩, ⟨25024,.quadratic (2851313816618073)⟩, ⟨25025,.quadratic (2851240630792438)⟩, ⟨25026,.quadratic (2851207126128167)⟩, ⟨25027,.quadratic (2851134126050331)⟩, ⟨25028,.quadratic (2851078489875872)⟩, ⟨25029,.quadratic (2851005668228068)⟩, ⟨25030,.quadratic (2850974002615855)⟩, ⟨25031,.quadratic (2850901368110727)⟩, ⟨25032,.quadratic (2850846117912617)⟩, ⟨25033,.quadratic (2850773661718877)⟩, ⟨25034,.quadratic (2850742300619521)⟩, ⟨25035,.quadratic (2850669858800761)⟩, ⟨25036,.quadratic (2850666429448705)⟩, ⟨25037,.quadratic (2850593899198334)⟩, ⟨25038,.quadratic (2850563578379982)⟩, ⟨25039,.quadratic (2850491237699656)⟩, ⟨25040,.quadratic (2850434917510501)⟩, ⟨25041,.quadratic (2850362753939511)⟩, ⟨25042,.quadratic (2850333325529716)⟩, ⟨25043,.quadratic (2850261352880062)⟩, ⟨25044,.quadratic (2850206431954701)⟩, ⟨25045,.quadratic (2850134636919622)⟩, ⟨25046,.quadratic (2850106478384710)⟩, ⟨25047,.quadratic (2850034700810053)⟩, ⟨25048,.quadratic (2850029733807654)⟩, ⟨30389,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21501,.truncation 3⟩, ⟨27640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17950,.truncation 4⟩, ⟨23708,.truncation 2⟩, ⟨24891,.neighbor⟩, ⟨25049,.truncation 2⟩, ⟨31189,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20370,.truncation 3⟩, ⟨21501,.neighbor⟩, ⟨27253,.truncation 1⟩, ⟨27640,.neighbor⟩, ⟨28440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17949,.truncation 4⟩, ⟨23708,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31989,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20369,.truncation 3⟩, ⟨21501,.neighbor⟩, ⟨27253,.truncation 1⟩, ⟨28440,.neighbor⟩, ⟨28594,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17948,.truncation 4⟩, ⟨23708,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32789,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20290,.truncation 3⟩, ⟨20291,.neighbor⟩, ⟨20295,.truncation 3⟩, ⟨20296,.neighbor⟩, ⟨20301,.truncation 3⟩, ⟨20302,.neighbor⟩, ⟨20303,.truncation 3⟩, ⟨21501,.neighbor⟩, ⟨27253,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1399

namespace Stage1400

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17933,.truncation 4⟩, ⟨24879,.truncation 2⟩, ⟨24880,.quadratic (2859765630275205)⟩, ⟨24881,.quadratic (2859685458300867)⟩, ⟨24882,.quadratic (2859622486812309)⟩, ⟨24883,.quadratic (2859542468861458)⟩, ⟨24884,.quadratic (2859489387100512)⟩, ⟨24885,.quadratic (2859409555850944)⟩, ⟨24886,.quadratic (2859347397999024)⟩, ⟨24887,.quadratic (2859267721667587)⟩, ⟨24888,.quadratic (2859215969741386)⟩, ⟨24889,.quadratic (2859136480281621)⟩, ⟨24890,.quadratic (2859075469938408)⟩, ⟨24891,.quadratic (2858995970686640)⟩, ⟨24892,.quadratic (2859004993222271)⟩, ⟨24893,.quadratic (2858925423051371)⟩, ⟨24894,.quadratic (2858864470617396)⟩, ⟨24895,.quadratic (2858785057384309)⟩, ⟨24896,.quadratic (2858732292495239)⟩, ⟨24897,.quadratic (2858653065159341)⟩, ⟨24898,.quadratic (2858593839843861)⟩, ⟨24899,.quadratic (2858514770930816)⟩, ⟨24900,.quadratic (2858462382126261)⟩, ⟨24901,.quadratic (2858383498971982)⟩, ⟨24902,.quadratic (2858324526546653)⟩, ⟨24903,.quadratic (2858245635851992)⟩, ⟨24904,.quadratic (2858254177906211)⟩, ⟨24905,.quadratic (2858175214984848)⟩, ⟨24906,.quadratic (2858117211928068)⟩, ⟨24907,.quadratic (2858038408653638)⟩, ⟨24908,.quadratic (2857985001607980)⟩, ⟨24909,.quadratic (2857906383686637)⟩, ⟨24910,.quadratic (2857849207380438)⟩, ⟨24911,.quadratic (2857770750185961)⟩, ⟨24912,.quadratic (2857718684239502)⟩, ⟨24913,.quadratic (2857640412821228)⟩, ⟨24914,.quadratic (2857584401396558)⟩, ⟨24915,.quadratic (2857506124959458)⟩, ⟨24916,.quadratic (2857513218346320)⟩, ⟨24917,.quadratic (2857434869011197)⟩, ⟨24918,.quadratic (2857378925727384)⟩, ⟨24919,.quadratic (2857300737932167)⟩, ⟨24920,.quadratic (2857247653000800)⟩, ⟨24921,.quadratic (2857169650894769)⟩, ⟨24922,.quadratic (2857115454318071)⟩, ⟨24923,.quadratic (2857037614740771)⟩, ⟨24924,.quadratic (2856984908342450)⟩, ⟨24925,.quadratic (2856907254920074)⟩, ⟨24926,.quadratic (2856853318261984)⟩, ⟨24927,.quadratic (2856775659191920)⟩, ⟨24928,.quadratic (2856782265657086)⟩, ⟨24929,.quadratic (2856704533497014)⟩, ⟨24930,.quadratic (2856651580835721)⟩, ⟨24931,.quadratic (2856574012145908)⟩, ⟨24932,.quadratic (2856520279305598)⟩, ⟨24933,.quadratic (2856442896335656)⟩, ⟨24934,.quadratic (2856390781494521)⟩, ⟨24935,.quadratic (2856313562429204)⟩, ⟨24936,.quadratic (2856261181511071)⟩, ⟨24937,.quadratic (2856184148953952)⟩, ⟨24938,.quadratic (2856133218619932)⟩, ⟨24939,.quadratic (2856056181802674)⟩, ⟨24940,.quadratic (2856061324666872)⟩, ⟨24941,.quadratic (2855984213756237)⟩, ⟨24942,.quadratic (2855933350289146)⟩, ⟨24943,.quadratic (2855856403969037)⟩, ⟨24944,.quadratic (2855802993590911)⟩, ⟨24945,.quadratic (2855726233322678)⟩, ⟨24946,.quadratic (2855677135846545)⟩, ⟨24947,.quadratic (2855600541385403)⟩, ⟨24948,.quadratic (2855547511419332)⟩, ⟨24949,.quadratic (2855471102832481)⟩, ⟨24950,.quadratic (2855422276849226)⟩, ⟨24951,.quadratic (2855345865487587)⟩, ⟨24952,.quadratic (2855350514895520)⟩, ⟨24953,.quadratic (2855274028880620)⟩, ⟨24954,.quadratic (2855226197327422)⟩, ⟨24955,.quadratic (2855149878375175)⟩, ⟨24956,.quadratic (2855095813600343)⟩, ⟨24957,.quadratic (2855019680139869)⟩, ⟨24958,.quadratic (2854972698252577)⟩, ⟨24959,.quadratic (2854896732789832)⟩, ⟨24960,.quadratic (2854844031443209)⟩, ⟨24961,.quadratic (2854768252027279)⟩, ⟨24962,.quadratic (2854722472119306)⟩, ⟨24963,.quadratic (2854646691863530)⟩, ⟨24964,.quadratic (2854649863198460)⟩, ⟨24965,.quadratic (2854574006916962)⟩, ⟨24966,.quadratic (2854528297588091)⟩, ⟨24967,.quadratic (2854452610841130)⟩, ⟨24968,.quadratic (2854398872582367)⟩, ⟨24969,.quadratic (2854323370678346)⟩, ⟨24970,.quadratic (2854279446738840)⟩, ⟨24971,.quadratic (2854204115767298)⟩, ⟨24972,.quadratic (2854150760358898)⟩, ⟨24973,.quadratic (2854075614482159)⟩, ⟨24974,.quadratic (2854031972792421)⟩, ⟨24975,.quadratic (2853956827985522)⟩, ⟨24976,.quadratic (2853959501551130)⟩, ⟨24977,.quadratic (2853884278923080)⟩, ⟨24978,.quadratic (2853841642441486)⟩, ⟨24979,.quadratic (2853766592365189)⟩, ⟨24980,.quadratic (2853712193368653)⟩, ⟨24981,.quadratic (2853637327145759)⟩, ⟨24982,.quadratic (2853595552244275)⟩, ⟨24983,.quadratic (2853520859593412)⟩, ⟨24984,.quadratic (2853467834467178)⟩, ⟨24985,.quadratic (2853393325964752)⟩, ⟨24986,.quadratic (2853352772485235)⟩, ⟨24987,.quadratic (2853278267922331)⟩, ⟨24988,.quadratic (2853279446998672)⟩, ⟨24989,.quadratic (2853204862486372)⟩, ⟨24990,.quadratic (2853164385015244)⟩, ⟨24991,.quadratic (2853089976135453)⟩, ⟨24992,.quadratic (2853035903578318)⟩, ⟨24993,.quadratic (2852961677173288)⟩, ⟨24994,.quadratic (2852923005015122)⟩, ⟨24995,.quadratic (2852848955684824)⟩, ⟨24996,.quadratic (2852795266977371)⟩, ⟨24997,.quadratic (2852721400297991)⟩, ⟨24998,.quadratic (2852683019129673)⟩, ⟨24999,.quadratic (2852609158330479)⟩, ⟨25000,.quadratic (2852609827529920)⟩, ⟨25001,.quadratic (2852535884853169)⟩, ⟨25002,.quadratic (2852498520093991)⟩, ⟨25003,.quadratic (2852424756464457)⟩, ⟨25004,.quadratic (2852370013509030)⟩, ⟨25005,.quadratic (2852296431131882)⟩, ⟨25006,.quadratic (2852259939317254)⟩, ⟨25007,.quadratic (2852186537162421)⟩, ⟨25008,.quadratic (2852133178280221)⟩, ⟨25009,.quadratic (2852059957984898)⟩, ⟨25010,.quadratic (2852024709478285)⟩, ⟨25011,.quadratic (2851951498107768)⟩, ⟨25012,.quadratic (2851950656210805)⟩, ⟨25013,.quadratic (2851877360618032)⟩, ⟨25014,.quadratic (2851842189800752)⟩, ⟨25015,.quadratic (2851769076744301)⟩, ⟨25016,.quadratic (2851714660244992)⟩, ⟨25017,.quadratic (2851641727363372)⟩, ⟨25018,.quadratic (2851608382348049)⟩, ⟨25019,.quadratic (2851535633696020)⟩, ⟨25020,.quadratic (2851481603707851)⟩, ⟨25021,.quadratic (2851409034815755)⟩, ⟨25022,.quadratic (2851375990788567)⟩, ⟨25023,.quadratic (2851303434478608)⟩, ⟨25024,.quadratic (2851302076907000)⟩, ⟨25025,.quadratic (2851229434400020)⟩, ⟨25026,.quadratic (2851197425774458)⟩, ⟨25027,.quadratic (2851124969657824)⟩, ⟨25028,.quadratic (2851069876922028)⟩, ⟨25029,.quadratic (2850997599559494)⟩, ⟨25030,.quadratic (2850966477989939)⟩, ⟨25031,.quadratic (2850894388319176)⟩, ⟨25032,.quadratic (2850840691119274)⟩, ⟨25033,.quadratic (2850768780600288)⟩, ⟨25034,.quadratic (2850738920825195)⟩, ⟨25035,.quadratic (2850667025845754)⟩, ⟨25036,.quadratic (2850664142515030)⟩, ⟨25037,.quadratic (2850592159555996)⟩, ⟨25038,.quadratic (2850562385936912)⟩, ⟨25039,.quadratic (2850490592600012)⟩, ⟨30385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21487,.truncation 3⟩, ⟨27632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17933,.truncation 4⟩, ⟨23696,.truncation 2⟩, ⟨24879,.neighbor⟩, ⟨25039,.truncation 2⟩, ⟨31185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20354,.truncation 3⟩, ⟨20355,.neighbor⟩, ⟨20356,.truncation 3⟩, ⟨20361,.neighbor⟩, ⟨20362,.truncation 3⟩, ⟨21487,.neighbor⟩, ⟨27245,.truncation 1⟩, ⟨27632,.neighbor⟩, ⟨28432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17933,.truncation 4⟩, ⟨23696,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20353,.truncation 3⟩, ⟨21487,.neighbor⟩, ⟨27245,.truncation 1⟩, ⟨28432,.neighbor⟩, ⟨28589,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17932,.truncation 4⟩, ⟨23696,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32785,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20279,.truncation 3⟩, ⟨20280,.neighbor⟩, ⟨20288,.truncation 3⟩, ⟨21487,.neighbor⟩, ⟨27245,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1400

private def plans : List Plan := [⟨Stage1399.overrides,Stage1399.pieces⟩, ⟨Stage1400.overrides,Stage1400.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1400 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3549 (ordinaryHeadBands% 3549,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1398 Rebate800OrdinaryScanReads1396To1398.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1398<headSlot k) (high : headSlot k≤1400) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1399 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1400 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1399=3549 by decide +kernel] at lower
  rw [show firstHeadScore 1400=3553 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3549≤k := lower.trans starts
  have beforeEnd : k<3561 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1398 1400
    Rebate800OrdinaryScanReads1396To1398.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1398To1400

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1400To1402

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1401

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17915,.truncation 4⟩, ⟨24867,.truncation 2⟩, ⟨24868,.quadratic (2860412182548405)⟩, ⟨24869,.quadratic (2860331926861293)⟩, ⟨24870,.quadratic (2860267460194845)⟩, ⟨24871,.quadratic (2860187355600208)⟩, ⟨24872,.quadratic (2860135424294761)⟩, ⟨24873,.quadratic (2860055507925800)⟩, ⟨24874,.quadratic (2859991849964862)⟩, ⟨24875,.quadratic (2859912085967746)⟩, ⟨24876,.quadratic (2859861480623727)⟩, ⟨24877,.quadratic (2859781904817685)⟩, ⟨24878,.quadratic (2859719392196979)⟩, ⟨24879,.quadratic (2859639804763686)⟩, ⟨24880,.quadratic (2859650777540179)⟩, ⟨24881,.quadratic (2859571121105949)⟩, ⟨24882,.quadratic (2859508665587769)⟩, ⟨24883,.quadratic (2859429163499171)⟩, ⟨24884,.quadratic (2859377551901203)⟩, ⟨24885,.quadratic (2859298237020595)⟩, ⟨24886,.quadratic (2859237495800130)⟩, ⟨24887,.quadratic (2859158336699661)⟩, ⟨24888,.quadratic (2859107101523830)⟩, ⟨24889,.quadratic (2859028129308722)⟩, ⟨24890,.quadratic (2858967636771564)⟩, ⟨24891,.quadratic (2858888655453711)⟩, ⟨24892,.quadratic (2858899153021146)⟩, ⟨24893,.quadratic (2858820101190697)⟩, ⟨24894,.quadratic (2858760576595237)⟩, ⟨24895,.quadratic (2858681682532256)⟩, ⟨24896,.quadratic (2858629436232459)⟩, ⟨24897,.quadratic (2858550728081755)⟩, ⟨24898,.quadratic (2858492022035666)⟩, ⟨24899,.quadratic (2858413472569959)⟩, ⟨24900,.quadratic (2858362563392633)⟩, ⟨24901,.quadratic (2858284200446219)⟩, ⟨24902,.quadratic (2858226657886469)⟩, ⟨24903,.quadratic (2858148288003026)⟩, ⟨24904,.quadratic (2858157350635200)⟩, ⟨24905,.quadratic (2858078908941336)⟩, ⟨24906,.quadratic (2858021427083764)⟩, ⟨24907,.quadratic (2857943145203210)⟩, ⟨24908,.quadratic (2857891222815759)⟩, ⟨24909,.quadratic (2857813127085483)⟩, ⟨24910,.quadratic (2857757385188764)⟩, ⟨24911,.quadratic (2857679450809864)⟩, ⟨24912,.quadratic (2857627907428392)⟩, ⟨24913,.quadratic (2857550159239483)⟩, ⟨24914,.quadratic (2857494671224474)⟩, ⟨24915,.quadratic (2857416918031788)⟩, ⟨24916,.quadratic (2857425501031283)⟩, ⟨24917,.quadratic (2857347675820524)⟩, ⟨24918,.quadratic (2857293170369535)⟩, ⟨24919,.quadratic (2857215506887479)⟩, ⟨24920,.quadratic (2857162945944477)⟩, ⟨24921,.quadratic (2857085468481138)⟩, ⟨24922,.quadratic (2857031796357677)⟩, ⟨24923,.quadratic (2856954481309467)⟩, ⟨24924,.quadratic (2856903268583771)⟩, ⟨24925,.quadratic (2856826140542779)⟩, ⟨24926,.quadratic (2856773646714384)⟩, ⟨24927,.quadratic (2856696513285272)⟩, ⟨24928,.quadratic (2856703644930106)⟩, ⟨24929,.quadratic (2856626438703154)⟩, ⟨24930,.quadratic (2856574011923775)⟩, ⟨24931,.quadratic (2856496968907166)⟩, ⟨24932,.quadratic (2856444733611003)⟩, ⟨24933,.quadratic (2856367877035440)⟩, ⟨24934,.quadratic (2856317206124922)⟩, ⟨24935,.quadratic (2856240513616849)⟩, ⟨24936,.quadratic (2856188659001581)⟩, ⟨24937,.quadratic (2856112153087637)⟩, ⟨24938,.quadratic (2856061749542929)⟩, ⟨24939,.quadratic (2855985239594828)⟩, ⟨24940,.quadratic (2855991884432442)⟩, ⟨24941,.quadratic (2855915300863754)⟩, ⟨24942,.quadratic (2855865887427469)⟩, ⟨24943,.quadratic (2855789469381245)⟩, ⟨24944,.quadratic (2855736586923639)⟩, ⟨24945,.quadratic (2855660354847719)⟩, ⟨24946,.quadratic (2855611785829980)⟩, ⟨24947,.quadratic (2855535720138720)⟩, ⟨24948,.quadratic (2855484197066057)⟩, ⟨24949,.quadratic (2855408317608794)⟩, ⟨24950,.quadratic (2855360946499762)⟩, ⟨24951,.quadratic (2855285065175634)⟩, ⟨24952,.quadratic (2855290244288945)⟩, ⟨24953,.quadratic (2855214288188438)⟩, ⟨24954,.quadratic (2855166986613077)⟩, ⟨24955,.quadratic (2855091198175547)⟩, ⟨24956,.quadratic (2855038645290008)⟩, ⟨24957,.quadratic (2854963042745392)⟩, ⟨24958,.quadratic (2854917517069596)⟩, ⟨24959,.quadratic (2854842083361930)⟩, ⟨24960,.quadratic (2854789913314364)⟩, ⟨24961,.quadratic (2854714665454302)⟩, ⟨24962,.quadratic (2854669417164629)⟩, ⟨24963,.quadratic (2854594169051150)⟩, ⟨24964,.quadratic (2854598856991170)⟩, ⟨24965,.quadratic (2854523533230967)⟩, ⟨24966,.quadratic (2854479286600617)⟩, ⟨24967,.quadratic (2854404133092649)⟩, ⟨24968,.quadratic (2854350927840653)⟩, ⟨24969,.quadratic (2854275959150785)⟩, ⟨24970,.quadratic (2854232568470308)⟩, ⟨24971,.quadratic (2854157770997190)⟩, ⟨24972,.quadratic (2854105935901937)⟩, ⟨24973,.quadratic (2854031323671437)⟩, ⟨24974,.quadratic (2853989148611936)⟩, ⟨24975,.quadratic (2853914538117674)⟩, ⟨24976,.quadratic (2853917745508681)⟩, ⟨24977,.quadratic (2853843057108695)⟩, ⟨24978,.quadratic (2853800954778777)⟩, ⟨24979,.quadratic (2853726439159106)⟩, ⟨24980,.quadratic (2853673564379771)⟩, ⟨24981,.quadratic (2853599232937756)⟩, ⟨24982,.quadratic (2853558928644723)⟩, ⟨24983,.quadratic (2853484771579467)⟩, ⟨24984,.quadratic (2853432281250602)⟩, ⟨24985,.quadratic (2853358307990323)⟩, ⟨24986,.quadratic (2853318289802433)⟩, ⟨24987,.quadratic (2853244320991298)⟩, ⟨24988,.quadratic (2853247028077952)⟩, ⟨24989,.quadratic (2853172979298819)⟩, ⟨24990,.quadratic (2853133974904258)⟩, ⟨24991,.quadratic (2853060102778813)⟩, ⟨24992,.quadratic (2853006566368612)⟩, ⟨24993,.quadratic (2852932876658740)⟩, ⟨24994,.quadratic (2852894741531659)⟩, ⟨24995,.quadratic (2852821229501938)⟩, ⟨24996,.quadratic (2852769073137153)⟩, ⟨24997,.quadratic (2852695744134385)⟩, ⟨24998,.quadratic (2852658839537845)⟩, ⟨24999,.quadratic (2852585517351114)⟩, ⟨25000,.quadratic (2852586724643619)⟩, ⟨25001,.quadratic (2852513320634417)⟩, ⟨25002,.quadratic (2852476494584034)⟩, ⟨25003,.quadratic (2852403270071678)⟩, ⟨25004,.quadratic (2852350064094212)⟩, ⟨25005,.quadratic (2852277021116240)⟩, ⟨25006,.quadratic (2852242013789545)⟩, ⟨25007,.quadratic (2852169152275606)⟩, ⟨25008,.quadratic (2852116333649092)⟩, ⟨25009,.quadratic (2852043653509564)⟩, ⟨25010,.quadratic (2852008945387422)⟩, ⟨25011,.quadratic (2851936275241342)⟩, ⟨25012,.quadratic (2851936975434210)⟩, ⟨25013,.quadratic (2851864221193599)⟩, ⟨25014,.quadratic (2851830536730931)⟩, ⟨25015,.quadratic (2851757966172058)⟩, ⟨25016,.quadratic (2851704091727723)⟩, ⟨25017,.quadratic (2851631701223241)⟩, ⟨25018,.quadratic (2851598898801173)⟩, ⟨25019,.quadratic (2851526693025995)⟩, ⟨25020,.quadratic (2851474209779401)⟩, ⟨25021,.quadratic (2851402184570957)⟩, ⟨25022,.quadratic (2851370635809511)⟩, ⟨25023,.quadratic (2851298624052656)⟩, ⟨25024,.quadratic (2851297810551520)⟩, ⟨25025,.quadratic (2851225712976803)⟩, ⟨25026,.quadratic (2851194249084127)⟩, ⟨25027,.quadratic (2851122338679016)⟩, ⟨25028,.quadratic (2851068798386280)⟩, ⟨25029,.quadratic (2850997067618363)⟩, ⟨30381,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21473,.truncation 3⟩, ⟨27624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17915,.truncation 4⟩, ⟨23684,.truncation 2⟩, ⟨24867,.neighbor⟩, ⟨25029,.truncation 2⟩, ⟨31181,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20345,.truncation 3⟩, ⟨20346,.neighbor⟩, ⟨20347,.truncation 3⟩, ⟨20348,.neighbor⟩, ⟨20352,.truncation 3⟩, ⟨21473,.neighbor⟩, ⟨27237,.truncation 1⟩, ⟨27624,.neighbor⟩, ⟨28424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17914,.truncation 4⟩, ⟨23684,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31981,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20338,.truncation 3⟩, ⟨21473,.neighbor⟩, ⟨27237,.truncation 1⟩, ⟨28424,.neighbor⟩, ⟨28584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17914,.truncation 4⟩, ⟨23684,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32781,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20272,.truncation 3⟩, ⟨21473,.neighbor⟩, ⟨27237,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1401

namespace Stage1402

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17898,.truncation 4⟩, ⟨24855,.truncation 2⟩, ⟨24856,.quadratic (2861057883926289)⟩, ⟨24857,.quadratic (2860977545328775)⟩, ⟨24858,.quadratic (2860911594533587)⟩, ⟨24859,.quadratic (2860831404353713)⟩, ⟨24860,.quadratic (2860780614310499)⟩, ⟨24861,.quadratic (2860700613793690)⟩, ⟨24862,.quadratic (2860635467735380)⟩, ⟨24863,.quadratic (2860555616728744)⟩, ⟨24864,.quadratic (2860506148830217)⟩, ⟨24865,.quadratic (2860426487872082)⟩, ⟨24866,.quadratic (2860362477346260)⟩, ⟨24867,.quadratic (2860282802278855)⟩, ⟨24868,.quadratic (2860295712236024)⟩, ⟨24869,.quadratic (2860215970540209)⟩, ⟨24870,.quadratic (2860152018417430)⟩, ⟨24871,.quadratic (2860072428408934)⟩, ⟨24872,.quadratic (2860021961983508)⟩, ⟨24873,.quadratic (2859942560550300)⟩, ⟨24874,.quadratic (2859880319197987)⟩, ⟨24875,.quadratic (2859801070947929)⟩, ⟨24876,.quadratic (2859750980864680)⟩, ⟨24877,.quadratic (2859671920773635)⟩, ⟨24878,.quadratic (2859609924345886)⟩, ⟨24879,.quadratic (2859530853103702)⟩, ⟨24880,.quadratic (2859543295284098)⟩, ⟨24881,.quadratic (2859464155597552)⟩, ⟨24882,.quadratic (2859403116123155)⟩, ⟨24883,.quadratic (2859324131719312)⟩, ⟨24884,.quadratic (2859273037159812)⟩, ⟨24885,.quadratic (2859194239846132)⟩, ⟨24886,.quadratic (2859134016672288)⟩, ⟨24887,.quadratic (2859055375706607)⟩, ⟨24888,.quadratic (2859005614703851)⟩, ⟨24889,.quadratic (2858927161021030)⟩, ⟨24890,.quadratic (2858868095309151)⟩, ⟨24891,.quadratic (2858789633229455)⟩, ⟨24892,.quadratic (2858800649574911)⟩, ⟨24893,.quadratic (2858722117226924)⟩, ⟨24894,.quadratic (2858663112135831)⟩, ⟨24895,.quadratic (2858584737843288)⟩, ⟨24896,.quadratic (2858533970499449)⟩, ⟨24897,.quadratic (2858455782954626)⟩, ⟨24898,.quadratic (2858398506161833)⟩, ⟨24899,.quadratic (2858320477945055)⟩, ⟨24900,.quadratic (2858270089739562)⟩, ⟨24901,.quadratic (2858192248306652)⟩, ⟨24902,.quadratic (2858135227487321)⟩, ⟨24903,.quadratic (2858057379446639)⟩, ⟨24904,.quadratic (2858067926049447)⟩, ⟨24905,.quadratic (2857990006991066)⟩, ⟨24906,.quadratic (2857933958981704)⟩, ⟨24907,.quadratic (2857856200232056)⟩, ⟨24908,.quadratic (2857804800590092)⟩, ⟨24909,.quadratic (2857727228287367)⟩, ⟨24910,.quadratic (2857672009696527)⟩, ⟨24911,.quadratic (2857594598532833)⟩, ⟨24912,.quadratic (2857544543641603)⟩, ⟨24913,.quadratic (2857467319460566)⟩, ⟨24914,.quadratic (2857413268154090)⟩, ⟨24915,.quadratic (2857336039208493)⟩, ⟨24916,.quadratic (2857345146201307)⟩, ⟨24917,.quadratic (2857267845660931)⟩, ⟨24918,.quadratic (2857213864773798)⟩, ⟨24919,.quadratic (2857136725782151)⟩, ⟨24920,.quadratic (2857085657248162)⟩, ⟨24921,.quadratic (2857008705101273)⟩, ⟨24922,.quadratic (2856956474671066)⟩, ⟨24923,.quadratic (2856879685124014)⟩, ⟨24924,.quadratic (2856828997354501)⟩, ⟨24925,.quadratic (2856752394989281)⟩, ⟨24926,.quadratic (2856700426799629)⟩, ⟨24927,.quadratic (2856623818906634)⟩, ⟨24928,.quadratic (2856632446956328)⟩, ⟨24929,.quadratic (2856555766898819)⟩, ⟨24930,.quadratic (2856504782878394)⟩, ⟨24931,.quadratic (2856428266542128)⟩, ⟨24932,.quadratic (2856376557620807)⟩, ⟨24933,.quadratic (2856300227618974)⟩, ⟨24934,.quadratic (2856250083616794)⟩, ⟨24935,.quadratic (2856173918320870)⟩, ⟨24936,.quadratic (2856123564910071)⟩, ⟨24937,.quadratic (2856047586652837)⟩, ⟨24938,.quadratic (2855998632455834)⟩, ⟨24939,.quadratic (2855922651078617)⟩, ⟨24940,.quadratic (2855929824013463)⟩, ⟨24941,.quadratic (2855853768869280)⟩, ⟨24942,.quadratic (2855804884167745)⟩, ⟨24943,.quadratic (2855728995160171)⟩, ⟨24944,.quadratic (2855677618727652)⟩, ⟨24945,.quadratic (2855601915950946)⟩, ⟨24946,.quadratic (2855554800834087)⟩, ⟨24947,.quadratic (2855479265353301)⟩, ⟨24948,.quadratic (2855428272333349)⟩, ⟨24949,.quadratic (2855352923094450)⟩, ⟨24950,.quadratic (2855306082158540)⟩, ⟨24951,.quadratic (2855230731510828)⟩, ⟨24952,.quadratic (2855237421495617)⟩, ⟨24953,.quadratic (2855161996522199)⟩, ⟨24954,.quadratic (2855116150387840)⟩, ⟨24955,.quadratic (2855040893847272)⟩, ⟨24956,.quadratic (2854988872487032)⟩, ⟨24957,.quadratic (2854913801850787)⟩, ⟨24958,.quadratic (2854868808111619)⟩, ⟨24959,.quadratic (2854793906527106)⟩, ⟨24960,.quadratic (2854743252042247)⟩, ⟨24961,.quadratic (2854668536775665)⟩, ⟨24962,.quadratic (2854624750101089)⟩, ⟨24963,.quadratic (2854550034996886)⟩, ⟨24964,.quadratic (2854555255577700)⟩, ⟨24965,.quadratic (2854480464774241)⟩, ⟨24966,.quadratic (2854436751162629)⟩, ⟨24967,.quadratic (2854362130883558)⟩, ⟨24968,.quadratic (2854310444627346)⟩, ⟨24969,.quadratic (2854236009506148)⟩, ⟨24970,.quadratic (2854194084208944)⟩, ⟨24971,.quadratic (2854119820854407)⟩, ⟨24972,.quadratic (2854068519456693)⟩, ⟨24973,.quadratic (2853994441305659)⟩, ⟨24974,.quadratic (2853952800226226)⟩, ⟨24975,.quadratic (2853878724142822)⟩, ⟨24976,.quadratic (2853883454431500)⟩, ⟨24977,.quadratic (2853809300496418)⟩, ⟨24978,.quadratic (2853768667614819)⟩, ⟨24979,.quadratic (2853694687429360)⟩, ⟨24980,.quadratic (2853642347310177)⟩, ⟨24981,.quadratic (2853568550937037)⟩, ⟨24982,.quadratic (2853528781962430)⟩, ⟨24983,.quadratic (2853455160544297)⟩, ⟨24984,.quadratic (2853404197184285)⟩, ⟨24985,.quadratic (2853330759842163)⟩, ⟨24986,.quadratic (2853292213966142)⟩, ⟨24987,.quadratic (2853218782129034)⟩, ⟨24988,.quadratic (2853222025583738)⟩, ⟨24989,.quadratic (2853148513807229)⟩, ⟨24990,.quadratic (2853110046557925)⟩, ⟨24991,.quadratic (2853036711934528)⟩, ⟨24992,.quadratic (2852984707098992)⟩, ⟨24993,.quadratic (2852911555373739)⟩, ⟨24994,.quadratic (2852874895893325)⟩, ⟨24995,.quadratic (2852801922720232)⟩, ⟨24996,.quadratic (2852750304768780)⟩, ⟨24997,.quadratic (2852677514434403)⟩, ⟨24998,.quadratic (2852641148618305)⟩, ⟨24999,.quadratic (2852568365940500)⟩, ⟨25000,.quadratic (2852571109491167)⟩, ⟨25001,.quadratic (2852498245079745)⟩, ⟨25002,.quadratic (2852462902674931)⟩, ⟨25003,.quadratic (2852390219075517)⟩, ⟨25004,.quadratic (2852337553824399)⟩, ⟨25005,.quadratic (2852265051567501)⟩, ⟨25006,.quadratic (2852230585175009)⟩, ⟨25007,.quadratic (2852158265040986)⟩, ⟨25008,.quadratic (2852106987542817)⟩, ⟨25009,.quadratic (2852034849190391)⟩, ⟨25010,.quadratic (2852001626623833)⟩, ⟨25011,.quadratic (2851929499146398)⟩, ⟨25012,.quadratic (2851930741628206)⟩, ⟨25013,.quadratic (2851858530129307)⟩, ⟨25014,.quadratic (2851825388558818)⟩, ⟨25015,.quadratic (2851753361468101)⟩, ⟨25016,.quadratic (2851701033267200)⟩, ⟨25017,.quadratic (2851629187092020)⟩, ⟨25018,.quadratic (2851597879554378)⟩, ⟨25019,.quadratic (2851526219207120)⟩, ⟨30377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21460,.truncation 3⟩, ⟨27616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17897,.truncation 4⟩, ⟨23672,.truncation 2⟩, ⟨24855,.neighbor⟩, ⟨25020,.truncation 2⟩, ⟨31177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20336,.truncation 3⟩, ⟨21460,.neighbor⟩, ⟨27229,.truncation 1⟩, ⟨27616,.neighbor⟩, ⟨28416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17896,.truncation 4⟩, ⟨23672,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20322,.truncation 3⟩, ⟨21460,.neighbor⟩, ⟨27229,.truncation 1⟩, ⟨28416,.neighbor⟩, ⟨28578,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17895,.truncation 4⟩, ⟨23672,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32777,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20256,.truncation 3⟩, ⟨21460,.neighbor⟩, ⟨27229,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1402

private def plans : List Plan := [⟨Stage1401.overrides,Stage1401.pieces⟩, ⟨Stage1402.overrides,Stage1402.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1402 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3557 (ordinaryHeadBands% 3557,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1400 Rebate800OrdinaryScanReads1398To1400.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1400<headSlot k) (high : headSlot k≤1402) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1401 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1402 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1401=3557 by decide +kernel] at lower
  rw [show firstHeadScore 1402=3561 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3557≤k := lower.trans starts
  have beforeEnd : k<3569 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1400 1402
    Rebate800OrdinaryScanReads1398To1400.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1400To1402

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1402To1404

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1403

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17881,.truncation 4⟩, ⟨24843,.truncation 2⟩, ⟨24844,.quadratic (2861702740958824)⟩, ⟨24845,.quadratic (2861622319638476)⟩, ⟨24846,.quadratic (2861554894342653)⟩, ⟨24847,.quadratic (2861474618842750)⟩, ⟨24848,.quadratic (2861424961719123)⟩, ⟨24849,.quadratic (2861344877403013)⟩, ⟨24850,.quadratic (2861278251775278)⟩, ⟨24851,.quadratic (2861198314191196)⟩, ⟨24852,.quadratic (2861149975343102)⟩, ⟨24853,.quadratic (2861070229175022)⟩, ⟨24854,.quadratic (2861004732659560)⟩, ⟨24855,.quadratic (2860924970738410)⟩, ⟨24856,.quadratic (2860939805303758)⟩, ⟨24857,.quadratic (2860859979147036)⟩, ⟨24858,.quadratic (2860794541159856)⟩, ⟨24859,.quadratic (2860714863945276)⟩, ⟨24860,.quadratic (2860665533448747)⟩, ⟨24861,.quadratic (2860586046371398)⟩, ⟨24862,.quadratic (2860522311133107)⟩, ⟨24863,.quadratic (2860442974524837)⟩, ⟨24864,.quadratic (2860394020640056)⟩, ⟨24865,.quadratic (2860314873873567)⟩, ⟨24866,.quadratic (2860251378206741)⟩, ⟨24867,.quadratic (2860172217858472)⟩, ⟨24868,.quadratic (2860186591708545)⟩, ⟨24869,.quadratic (2860107365123070)⟩, ⟨24870,.quadratic (2860044828819021)⟩, ⟨24871,.quadratic (2859965754885279)⟩, ⟨24872,.quadratic (2859915804033774)⟩, ⟨24873,.quadratic (2859836918693575)⟩, ⟨24874,.quadratic (2859775193957291)⟩, ⟨24875,.quadratic (2859696462351618)⟩, ⟨24876,.quadratic (2859647840889220)⟩, ⟨24877,.quadratic (2859569297867250)⟩, ⟨24878,.quadratic (2859508716713836)⟩, ⟨24879,.quadratic (2859430163356341)⟩, ⟨24880,.quadratic (2859443122792342)⟩, ⟨24881,.quadratic (2859364500864329)⟩, ⟨24882,.quadratic (2859303979445437)⟩, ⟨24883,.quadratic (2859225513244809)⟩, ⟨24884,.quadratic (2859175891972944)⟩, ⟨24885,.quadratic (2859097613488294)⟩, ⟨24886,.quadratic (2859038816354490)⟩, ⟨24887,.quadratic (2858960694949032)⟩, ⟨24888,.quadratic (2858911453131789)⟩, ⟨24889,.quadratic (2858833519328715)⟩, ⟨24890,.quadratic (2858774973530795)⟩, ⟨24891,.quadratic (2858697031658754)⟩, ⟨24892,.quadratic (2858709526276184)⟩, ⟨24893,.quadratic (2858631514819423)⟩, ⟨24894,.quadratic (2858573938501314)⟩, ⟨24895,.quadratic (2858496085905104)⟩, ⟨24896,.quadratic (2858445839927454)⟩, ⟨24897,.quadratic (2858368174339776)⟩, ⟨24898,.quadratic (2858311419750396)⟩, ⟨24899,.quadratic (2858233913691353)⟩, ⟨24900,.quadratic (2858185008556146)⟩, ⟨24901,.quadratic (2858107689956265)⟩, ⟨24902,.quadratic (2858052101858322)⟩, ⟨24903,.quadratic (2857974776918760)⟩, ⟨24904,.quadratic (2857985846231072)⟩, ⟨24905,.quadratic (2857908450484129)⟩, ⟨24906,.quadratic (2857852925684211)⟩, ⟨24907,.quadratic (2857775690084479)⟩, ⟨24908,.quadratic (2857725777853947)⟩, ⟨24909,.quadratic (2857648729586851)⟩, ⟨24910,.quadratic (2857594946789805)⟩, ⟨24911,.quadratic (2857518059834231)⟩, ⟨24912,.quadratic (2857468528762481)⟩, ⟨24913,.quadratic (2857391829187077)⟩, ⟨24914,.quadratic (2857338302339838)⟩, ⟨24915,.quadratic (2857261597745772)⟩, ⟨24916,.quadratic (2857272195837830)⟩, ⟨24917,.quadratic (2857195420357141)⟩, ⟨24918,.quadratic (2857142879891544)⟩, ⟨24919,.quadratic (2857066266263829)⟩, ⟨24920,.quadratic (2857015722639646)⟩, ⟨24921,.quadratic (2856939295944273)⟩, ⟨24922,.quadratic (2856887591013218)⟩, ⟨24923,.quadratic (2856811327125703)⟩, ⟨24924,.quadratic (2856762134742827)⟩, ⟨24925,.quadratic (2856686058477679)⟩, ⟨24926,.quadratic (2856635532136560)⟩, ⟨24927,.quadratic (2856559451265706)⟩, ⟨24928,.quadratic (2856568606016807)⟩, ⟨24929,.quadratic (2856492452847431)⟩, ⟨24930,.quadratic (2856441996088639)⟩, ⟨24931,.quadratic (2856366007261339)⟩, ⟨24932,.quadratic (2856315798627012)⟩, ⟨24933,.quadratic (2856239996513347)⟩, ⟨24934,.quadratic (2856191301099736)⟩, ⟨24935,.quadratic (2856115664642434)⟩, ⟨24936,.quadratic (2856065839559890)⟩, ⟨24937,.quadratic (2855990389896606)⟩, ⟨24938,.quadratic (2855941964501338)⟩, ⟨24939,.quadratic (2855866512335742)⟩, ⟨24940,.quadratic (2855875190545141)⟩, ⟨24941,.quadratic (2855799665003495)⟩, ⟨24942,.quadratic (2855752233359578)⟩, ⟨24943,.quadratic (2855676874723523)⟩, ⟨24944,.quadratic (2855626028428753)⟩, ⟨24945,.quadratic (2855550856081225)⟩, ⟨24946,.quadratic (2855504271406768)⟩, ⟨24947,.quadratic (2855429266744470)⟩, ⟨24948,.quadratic (2855379783721170)⟩, ⟨24949,.quadratic (2855304965960990)⟩, ⟨24950,.quadratic (2855259579745647)⟩, ⟨24951,.quadratic (2855184760975345)⟩, ⟨24952,.quadratic (2855191982549515)⟩, ⟨24953,.quadratic (2855117089556291)⟩, ⟨24954,.quadratic (2855071775320733)⟩, ⟨24955,.quadratic (2854997050674632)⟩, ⟨24956,.quadratic (2854946543407809)⟩, ⟨24957,.quadratic (2854872005108228)⟩, ⟨24958,.quadratic (2854828471701268)⟩, ⟨24959,.quadratic (2854754102857012)⟩, ⟨24960,.quadratic (2854703980805890)⟩, ⟨24961,.quadratic (2854629798418854)⟩, ⟨24962,.quadratic (2854586544565407)⟩, ⟨24963,.quadratic (2854512362497043)⟩, ⟨24964,.quadratic (2854519100839017)⟩, ⟨24965,.quadratic (2854444843455928)⟩, ⟨24966,.quadratic (2854402594009969)⟩, ⟨24967,.quadratic (2854328507803581)⟩, ⟨24968,.quadratic (2854277355038746)⟩, ⟨24969,.quadratic (2854203453681852)⟩, ⟨24970,.quadratic (2854162062257155)⟩, ⟨24971,.quadratic (2854088333162972)⟩, ⟨24972,.quadratic (2854038553415769)⟩, ⟨24973,.quadratic (2853965009557031)⟩, ⟨24974,.quadratic (2853924836903007)⟩, ⟨24975,.quadratic (2853851296149176)⟩, ⟨24976,.quadratic (2853856561172542)⟩, ⟨24977,.quadratic (2853782942491102)⟩, ⟨24978,.quadratic (2853742845216256)⟩, ⟨24979,.quadratic (2853669400897773)⟩, ⟨24980,.quadratic (2853618586854735)⟩, ⟨24981,.quadratic (2853545326706700)⟩, ⟨24982,.quadratic (2853507029106753)⟩, ⟨24983,.quadratic (2853433944863278)⟩, ⟨24984,.quadratic (2853383518221611)⟩, ⟨24985,.quadratic (2853310618189525)⟩, ⟨24986,.quadratic (2853272609588930)⟩, ⟨24987,.quadratic (2853199715498132)⟩, ⟨24988,.quadratic (2853204489730667)⟩, ⟨24989,.quadratic (2853131515939537)⟩, ⟨24990,.quadratic (2853094523355444)⟩, ⟨24991,.quadratic (2853021727979174)⟩, ⟨24992,.quadratic (2852970261958287)⟩, ⟨24993,.quadratic (2852897649099942)⟩, ⟨24994,.quadratic (2852861528619781)⟩, ⟨24995,.quadratic (2852789095227568)⟩, ⟨24996,.quadratic (2852739012884698)⟩, ⟨24997,.quadratic (2852666762712083)⟩, ⟨24998,.quadratic (2852631880030173)⟩, ⟨24999,.quadratic (2852559638420100)⟩, ⟨25000,.quadratic (2852562922860207)⟩, ⟨25001,.quadratic (2852490599603764)⟩, ⟨25002,.quadratic (2852455798395540)⟩, ⟨25003,.quadratic (2852383656347310)⟩, ⟨25004,.quadratic (2852332531335496)⟩, ⟨25005,.quadratic (2852260571229462)⟩, ⟨25006,.quadratic (2852227589631349)⟩, ⟨25007,.quadratic (2852155812755700)⟩, ⟨25008,.quadratic (2852105078175573)⟩, ⟨25009,.quadratic (2852033483209556)⟩, ⟨25010,.quadratic (2852000804222407)⟩, ⟨25011,.quadratic (2851929221086512)⟩, ⟨30373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21446,.truncation 3⟩, ⟨27608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17881,.truncation 4⟩, ⟨23660,.truncation 2⟩, ⟨24843,.neighbor⟩, ⟨25011,.truncation 2⟩, ⟨31173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20320,.truncation 3⟩, ⟨21446,.neighbor⟩, ⟨27221,.truncation 1⟩, ⟨27608,.neighbor⟩, ⟨28408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17880,.truncation 4⟩, ⟨23660,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20306,.truncation 3⟩, ⟨21446,.neighbor⟩, ⟨27221,.truncation 1⟩, ⟨28408,.neighbor⟩, ⟨28573,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17879,.truncation 4⟩, ⟨23660,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32773,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20240,.truncation 3⟩, ⟨21446,.neighbor⟩, ⟨27221,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1403

namespace Stage1404

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17863,.truncation 4⟩, ⟨24831,.truncation 2⟩, ⟨24832,.quadratic (2862346749463818)⟩, ⟨24833,.quadratic (2862266246378934)⟩, ⟨24834,.quadratic (2862197358730417)⟩, ⟨24835,.quadratic (2862116998854558)⟩, ⟨24836,.quadratic (2862068466087191)⟩, ⟨24837,.quadratic (2861988298655535)⟩, ⟨24838,.quadratic (2861920205518396)⟩, ⟨24839,.quadratic (2861840182469111)⟩, ⟨24840,.quadratic (2861792964054263)⟩, ⟨24841,.quadratic (2861713133649720)⟩, ⟨24842,.quadratic (2861646163600911)⟩, ⟨24843,.quadratic (2861566315295046)⟩, ⟨24844,.quadratic (2861583061370740)⟩, ⟨24845,.quadratic (2861503151051240)⟩, ⟨24846,.quadratic (2861436236928970)⟩, ⟨24847,.quadratic (2861356472873227)⟩, ⟨24848,.quadratic (2861308269700097)⟩, ⟨24849,.quadratic (2861228697300648)⟩, ⟨24850,.quadratic (2861163478547641)⟩, ⟨24851,.quadratic (2861084053771770)⟩, ⟨24852,.quadratic (2861036227552438)⟩, ⟨24853,.quadratic (2860956994191561)⟩, ⟨24854,.quadratic (2860892011007045)⟩, ⟨24855,.quadratic (2860812762286195)⟩, ⟨24856,.quadratic (2860829055413026)⟩, ⟨24857,.quadratic (2860749742895534)⟩, ⟨24858,.quadratic (2860685715036824)⟩, ⟨24859,.quadratic (2860606552352867)⟩, ⟨24860,.quadratic (2860557735950023)⟩, ⟨24861,.quadratic (2860478763238764)⟩, ⟨24862,.quadratic (2860415543081135)⟩, ⟨24863,.quadratic (2860336721519563)⟩, ⟨24864,.quadratic (2860289230775444)⟩, ⟨24865,.quadratic (2860210599496543)⟩, ⟨24866,.quadratic (2860148519060850)⟩, ⟨24867,.quadratic (2860069875239065)⟩, ⟨24868,.quadratic (2860084764949790)⟩, ⟨24869,.quadratic (2860006054778010)⟩, ⟨24870,.quadratic (2859944035329263)⟩, ⟨24871,.quadratic (2859865478239791)⟩, ⟨24872,.quadratic (2859816995157736)⟩, ⟨24873,.quadratic (2859738627077677)⟩, ⟨24874,.quadratic (2859678316617489)⟩, ⟨24875,.quadratic (2859600102964426)⟩, ⟨24876,.quadratic (2859551998945696)⟩, ⟨24877,.quadratic (2859473973978614)⟩, ⟨24878,.quadratic (2859413911114936)⟩, ⟨24879,.quadratic (2859335876282618)⟩, ⟨24880,.quadratic (2859350308341612)⟩, ⟨24881,.quadratic (2859272205639106)⟩, ⟨24882,.quadratic (2859213109651396)⟩, ⟨24883,.quadratic (2859135163446786)⟩, ⟨24884,.quadratic (2859086061752618)⟩, ⟨24885,.quadratic (2859008303432523)⟩, ⟨24886,.quadratic (2858950026751730)⟩, ⟨24887,.quadratic (2858872426000862)⟩, ⟨24888,.quadratic (2858824661774659)⟩, ⟨24889,.quadratic (2858747249305619)⟩, ⟨24890,.quadratic (2858690131724467)⟩, ⟨24891,.quadratic (2858612711862455)⟩, ⟨24892,.quadratic (2858625728025491)⟩, ⟨24893,.quadratic (2858548238722875)⟩, ⟨24894,.quadratic (2858491184504470)⟩, ⟨24895,.quadratic (2858413854036599)⟩, ⟨24896,.quadratic (2858365090015471)⟩, ⟨24897,.quadratic (2858287947144970)⟩, ⟨24898,.quadratic (2858232624160157)⟩, ⟨24899,.quadratic (2858155641136622)⟩, ⟨24900,.quadratic (2858107258716001)⟩, ⟨24901,.quadratic (2858030463455448)⟩, ⟨24902,.quadratic (2857975398677126)⟩, ⟨24903,.quadratic (2857898596849139)⟩, ⟨24904,.quadratic (2857911152317998)⟩, ⟨24905,.quadratic (2857834280542033)⟩, ⟨24906,.quadratic (2857780190408629)⟩, ⟨24907,.quadratic (2857703478878082)⟩, ⟨24908,.quadratic (2857654090244846)⟩, ⟨24909,.quadratic (2857577566327309)⟩, ⟨24910,.quadratic (2857524307747693)⟩, ⟨24911,.quadratic (2857447945007382)⟩, ⟨24912,.quadratic (2857399903904259)⟩, ⟨24913,.quadratic (2857323729164852)⟩, ⟨24914,.quadratic (2857271641573137)⟩, ⟨24915,.quadratic (2857195462465792)⟩, ⟨24916,.quadratic (2857206585539589)⟩, ⟨24917,.quadratic (2857130335441400)⟩, ⟨24918,.quadratic (2857078320593753)⟩, ⟨24919,.quadratic (2857002232967116)⟩, ⟨24920,.quadratic (2856953183967897)⟩, ⟨24921,.quadratic (2856877283686316)⟩, ⟨24922,.quadratic (2856827019929384)⟩, ⟨24923,.quadratic (2856751283359669)⟩, ⟨24924,.quadratic (2856702617853854)⟩, ⟨24925,.quadratic (2856627068707827)⟩, ⟨24926,.quadratic (2856577069903324)⟩, ⟨24927,.quadratic (2856501516809117)⟩, ⟨24928,.quadratic (2856512170986673)⟩, ⟨24929,.quadratic (2856436545874542)⟩, ⟨24930,.quadratic (2856387536738628)⟩, ⟨24931,.quadratic (2856312076922033)⟩, ⟨24932,.quadratic (2856262396961870)⟩, ⟨24933,.quadratic (2856187123744935)⟩, ⟨24934,.quadratic (2856138957327652)⟩, ⟨24935,.quadratic (2856063850243145)⟩, ⟨24936,.quadratic (2856015529425315)⟩, ⟨24937,.quadratic (2855940609574881)⟩, ⟨24938,.quadratic (2855893636469994)⟩, ⟨24939,.quadratic (2855818714817312)⟩, ⟨24940,.quadratic (2855827923389934)⟩, ⟨24941,.quadratic (2855752928628533)⟩, ⟨24942,.quadratic (2855706027743996)⟩, ⟨24943,.quadratic (2855631199907408)⟩, ⟨24944,.quadratic (2855581862574815)⟩, ⟨24945,.quadratic (2855507221777266)⟩, ⟨24946,.quadratic (2855462090749657)⟩, ⟨24947,.quadratic (2855387617736140)⟩, ⟨24948,.quadratic (2855338665937969)⟩, ⟨24949,.quadratic (2855264379901753)⟩, ⟨24950,.quadratic (2855219525346283)⟩, ⟨24951,.quadratic (2855145238202639)⟩, ⟨24952,.quadratic (2855153972562194)⟩, ⟨24953,.quadratic (2855079611828730)⟩, ⟨24954,.quadratic (2855035756687349)⟩, ⟨24955,.quadratic (2854961564588778)⟩, ⟨24956,.quadratic (2854911589628504)⟩, ⟨24957,.quadratic (2854837584060501)⟩, ⟨24958,.quadratic (2854794583304026)⟩, ⟨24959,.quadratic (2854720747450417)⟩, ⟨24960,.quadratic (2854672141850252)⟩, ⟨24961,.quadratic (2854598492569189)⟩, ⟨24962,.quadratic (2854556701730018)⟩, ⟨24963,.quadratic (2854483053583783)⟩, ⟨24964,.quadratic (2854490325280715)⟩, ⟨24965,.quadratic (2854416601489901)⟩, ⟨24966,.quadratic (2854374885943486)⟩, ⟨24967,.quadratic (2854301333893781)⟩, ⟨24968,.quadratic (2854251701746119)⟩, ⟨24969,.quadratic (2854178334866195)⟩, ⟨24970,.quadratic (2854138411107326)⟩, ⟨24971,.quadratic (2854065217561855)⟩, ⟨24972,.quadratic (2854015972769729)⟩, ⟨24973,.quadratic (2853942964470937)⟩, ⟨24974,.quadratic (2853903327537269)⟩, ⟨24975,.quadratic (2853830322851082)⟩, ⟨24976,.quadratic (2853837113189316)⟩, ⟨24977,.quadratic (2853764031039920)⟩, ⟨24978,.quadratic (2853725404221115)⟩, ⟨24979,.quadratic (2853652497320773)⟩, ⟨24980,.quadratic (2853602220314992)⟩, ⟨24981,.quadratic (2853529497477667)⟩, ⟨24982,.quadratic (2853491737224503)⟩, ⟨24983,.quadratic (2853419191117548)⟩, ⟨24984,.quadratic (2853370294540383)⟩, ⟨24985,.quadratic (2853297932692055)⟩, ⟨24986,.quadratic (2853261397925669)⟩, ⟨24987,.quadratic (2853189043352886)⟩, ⟨24988,.quadratic (2853194356868836)⟩, ⟨24989,.quadratic (2853121922507502)⟩, ⟨24990,.quadratic (2853085469471235)⟩, ⟨24991,.quadratic (2853013214030871)⟩, ⟨24992,.quadratic (2852963282664504)⟩, ⟨24993,.quadratic (2852891210400716)⟩, ⟨24994,.quadratic (2852856572258802)⟩, ⟨24995,.quadratic (2852784680104886)⟩, ⟨24996,.quadratic (2852735138884584)⟩, ⟨24997,.quadratic (2852663430229947)⟩, ⟨24998,.quadratic (2852629089042706)⟩, ⟨24999,.quadratic (2852557389572994)⟩, ⟨25000,.quadratic (2852562213760105)⟩, ⟨25001,.quadratic (2852490433297881)⟩, ⟨30369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21432,.truncation 3⟩, ⟨27600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17862,.truncation 4⟩, ⟨23648,.truncation 2⟩, ⟨24831,.neighbor⟩, ⟨25001,.truncation 2⟩, ⟨31169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20305,.truncation 3⟩, ⟨21432,.neighbor⟩, ⟨27213,.truncation 1⟩, ⟨27600,.neighbor⟩, ⟨28400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17862,.truncation 4⟩, ⟨23648,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20290,.truncation 3⟩, ⟨21432,.neighbor⟩, ⟨27213,.truncation 1⟩, ⟨28400,.neighbor⟩, ⟨28568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17861,.truncation 4⟩, ⟨23648,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32769,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20225,.truncation 3⟩, ⟨21432,.neighbor⟩, ⟨27213,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1404

private def plans : List Plan := [⟨Stage1403.overrides,Stage1403.pieces⟩, ⟨Stage1404.overrides,Stage1404.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1404 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3565 (ordinaryHeadBands% 3565,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1402 Rebate800OrdinaryScanReads1400To1402.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1402<headSlot k) (high : headSlot k≤1404) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1403 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1404 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1403=3565 by decide +kernel] at lower
  rw [show firstHeadScore 1404=3569 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3565≤k := lower.trans starts
  have beforeEnd : k<3577 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1402 1404
    Rebate800OrdinaryScanReads1400To1402.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1402To1404

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1404To1406

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1405

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17845,.truncation 4⟩, ⟨24819,.truncation 2⟩, ⟨24820,.quadratic (2862989909271129)⟩, ⟨24821,.quadratic (2862909324845861)⟩, ⟨24822,.quadratic (2862838986686007)⟩, ⟨24823,.quadratic (2862758543127924)⟩, ⟨24824,.quadratic (2862711126379248)⟩, ⟨24825,.quadratic (2862630876183851)⟩, ⟨24826,.quadratic (2862561328448871)⟩, ⟨24827,.quadratic (2862481220408856)⟩, ⟨24828,.quadratic (2862435114164955)⟩, ⟨24829,.quadratic (2862355199836245)⟩, ⟨24830,.quadratic (2862286767214425)⟩, ⟨24831,.quadratic (2862206833548378)⟩, ⟨24832,.quadratic (2862225477585486)⟩, ⟨24833,.quadratic (2862145483980098)⟩, ⟨24834,.quadratic (2862077106171182)⟩, ⟨24835,.quadratic (2861997256168489)⟩, ⟨24836,.quadratic (2861950171760852)⟩, ⟨24837,.quadratic (2861870514799302)⟩, ⟨24838,.quadratic (2861803823064762)⟩, ⟨24839,.quadratic (2861724311188049)⟩, ⟨24840,.quadratic (2861677603855133)⟩, ⟨24841,.quadratic (2861598284755486)⟩, ⟨24842,.quadratic (2861531826221096)⟩, ⟨24843,.quadratic (2861452489730504)⟩, ⟨24844,.quadratic (2861470689074508)⟩, ⟨24845,.quadratic (2861391291037238)⟩, ⟨24846,.quadratic (2861325783309136)⟩, ⟨24847,.quadratic (2861246532295552)⟩, ⟨24848,.quadratic (2861198841827215)⟩, ⟨24849,.quadratic (2861119782434253)⟩, ⟨24850,.quadratic (2861055077325856)⟩, ⟨24851,.quadratic (2860976165882940)⟩, ⟨24852,.quadratic (2860929797245970)⟩, ⟨24853,.quadratic (2860851077698414)⟩, ⟨24854,.quadratic (2860787503859847)⟩, ⟨24855,.quadratic (2860708769996111)⟩, ⟨24856,.quadratic (2860725577528489)⟩, ⟨24857,.quadratic (2860646779753732)⟩, ⟨24858,.quadratic (2860583267396909)⟩, ⟨24859,.quadratic (2860504620210864)⟩, ⟨24860,.quadratic (2860457266172368)⟩, ⟨24861,.quadratic (2860378809268631)⟩, ⟨24862,.quadratic (2860317003573240)⟩, ⟨24863,.quadratic (2860238698736959)⟩, ⟨24864,.quadratic (2860191724069678)⟩, ⟨24865,.quadratic (2860113609395181)⟩, ⟨24866,.quadratic (2860052045823624)⟩, ⟨24867,.quadratic (2859973918914412)⟩, ⟨24868,.quadratic (2859990275516557)⟩, ⟨24869,.quadratic (2859912082900579)⟩, ⟨24870,.quadratic (2859851476956935)⟩, ⟨24871,.quadratic (2859773438141052)⟩, ⟨24872,.quadratic (2859725472908759)⟩, ⟨24873,.quadratic (2859647623279397)⟩, ⟨24874,.quadratic (2859587831516749)⟩, ⟨24875,.quadratic (2859510136824166)⟩, ⟨24876,.quadratic (2859463504750708)⟩, ⟨24877,.quadratic (2859385999293328)⟩, ⟨24878,.quadratic (2859327361383500)⟩, ⟨24879,.quadratic (2859249846992739)⟩, ⟨24880,.quadratic (2859264799022404)⟩, ⟨24881,.quadratic (2859187216926549)⟩, ⟨24882,.quadratic (2859128641852731)⟩, ⟨24883,.quadratic (2859051216616135)⟩, ⟨24884,.quadratic (2859003591619810)⟩, ⟨24885,.quadratic (2858926354830147)⟩, ⟨24886,.quadratic (2858869505246628)⟩, ⟨24887,.quadratic (2858792426475860)⟩, ⟨24888,.quadratic (2858745183759478)⟩, ⟨24889,.quadratic (2858668293329091)⟩, ⟨24890,.quadratic (2858611697751991)⟩, ⟨24891,.quadratic (2858534799953347)⟩, ⟨24892,.quadratic (2858549297002543)⟩, ⟨24893,.quadratic (2858472330445018)⟩, ⟨24894,.quadratic (2858416706922625)⟩, ⟨24895,.quadratic (2858339899451448)⟩, ⟨24896,.quadratic (2858291657971763)⟩, ⟨24897,.quadratic (2858215038376108)⟩, ⟨24898,.quadratic (2858160238606647)⟩, ⟨24899,.quadratic (2858083778556608)⟩, ⟨24900,.quadratic (2858036880991982)⟩, ⟨24901,.quadratic (2857960609446935)⟩, ⟨24902,.quadratic (2857906978073361)⟩, ⟨24903,.quadratic (2857830700178274)⟩, ⟨24904,.quadratic (2857843779198567)⟩, ⟨24905,.quadratic (2857767431549143)⟩, ⟨24906,.quadratic (2857713865494573)⟩, ⟨24907,.quadratic (2857637678302543)⟩, ⟨24908,.quadratic (2857589778627764)⟩, ⟨24909,.quadratic (2857513779477445)⟩, ⟨24910,.quadratic (2857461959247494)⟩, ⟨24911,.quadratic (2857386122334240)⟩, ⟨24912,.quadratic (2857338606538417)⟩, ⟨24913,.quadratic (2857262957494820)⟩, ⟨24914,.quadratic (2857211395872989)⟩, ⟨24915,.quadratic (2857135743062161)⟩, ⟨24916,.quadratic (2857148359850853)⟩, ⟨24917,.quadratic (2857072636396651)⟩, ⟨24918,.quadratic (2857022061972761)⟩, ⟨24919,.quadratic (2856946501930572)⟩, ⟨24920,.quadratic (2856897980038715)⟩, ⟨24921,.quadratic (2856822607045230)⟩, ⟨24922,.quadratic (2856772870891514)⟩, ⟨24923,.quadratic (2856697662270611)⟩, ⟨24924,.quadratic (2856650495447609)⟩, ⟨24925,.quadratic (2856575474660881)⟩, ⟨24926,.quadratic (2856526922643348)⟩, ⟨24927,.quadratic (2856451898720257)⟩, ⟨24928,.quadratic (2856463081656645)⟩, ⟨24929,.quadratic (2856387985651160)⟩, ⟨24930,.quadratic (2856339505779567)⟩, ⟨24931,.quadratic (2856264575477262)⟩, ⟨24932,.quadratic (2856216398914792)⟩, ⟨24933,.quadratic (2856141655861121)⟩, ⟨24934,.quadratic (2856094941016980)⟩, ⟨24935,.quadratic (2856020364426029)⟩, ⟨24936,.quadratic (2855972574034824)⟩, ⟨24937,.quadratic (2855898185035637)⟩, ⟨24938,.quadratic (2855851742652036)⟩, ⟨24939,.quadratic (2855777351571179)⟩, ⟨24940,.quadratic (2855788067646690)⟩, ⟨24941,.quadratic (2855713604179419)⟩, ⟨24942,.quadratic (2855668155669941)⟩, ⟨24943,.quadratic (2855593859214559)⟩, ⟨24944,.quadratic (2855545052901487)⟩, ⟨24945,.quadratic (2855470943751285)⟩, ⟨24946,.quadratic (2855426344186978)⟩, ⟨24947,.quadratic (2855352402608422)⟩, ⟨24948,.quadratic (2855304962369566)⟩, ⟨24949,.quadratic (2855231208445398)⟩, ⟨24950,.quadratic (2855187811775351)⟩, ⟨24951,.quadratic (2855114057134083)⟩, ⟨24952,.quadratic (2855123323595173)⟩, ⟨24953,.quadratic (2855049495279688)⟩, ⟨24954,.quadratic (2855006172681890)⟩, ⟨24955,.quadratic (2854932513424198)⟩, ⟨24956,.quadratic (2854884053676768)⟩, ⟨24957,.quadratic (2854810581043241)⟩, ⟨24958,.quadratic (2854769042286342)⟩, ⟨24959,.quadratic (2854695740251223)⟩, ⟨24960,.quadratic (2854647668080502)⟩, ⟨24961,.quadratic (2854574552576212)⟩, ⟨24962,.quadratic (2854533295924045)⟩, ⟨24963,.quadratic (2854460182153880)⟩, ⟨24964,.quadratic (2854468973582584)⟩, ⟨24965,.quadratic (2854395784574532)⟩, ⟨24966,.quadratic (2854355535762140)⟩, ⟨24967,.quadratic (2854282519460974)⟩, ⟨24968,.quadratic (2854233422617458)⟩, ⟨24969,.quadratic (2854160591603824)⟩, ⟨24970,.quadratic (2854121203695377)⟩, ⟨24971,.quadratic (2854048546461130)⟩, ⟨24972,.quadratic (2854000826193664)⟩, ⟨24973,.quadratic (2853928354427620)⟩, ⟨24974,.quadratic (2853890186974818)⟩, ⟨24975,.quadratic (2853817720095820)⟩, ⟨24976,.quadratic (2853825047871178)⟩, ⟨24977,.quadratic (2853752503230724)⟩, ⟨24978,.quadratic (2853714413978085)⟩, ⟨24979,.quadratic (2853642045485040)⟩, ⟨24980,.quadratic (2853593297900128)⟩, ⟨24981,.quadratic (2853521113808304)⟩, ⟨24982,.quadratic (2853484826887637)⟩, ⟨24983,.quadratic (2853412820452987)⟩, ⟨24984,.quadratic (2853364463321583)⟩, ⟨24985,.quadratic (2853292641334934)⟩, ⟨24986,.quadratic (2853256646377416)⟩, ⟨24987,.quadratic (2853184831911325)⟩, ⟨24988,.quadratic (2853191679200384)⟩, ⟨24989,.quadratic (2853119785795768)⟩, ⟨24990,.quadratic (2853084814340119)⟩, ⟨24991,.quadratic (2853013100725782)⟩, ⟨30365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21420,.truncation 3⟩, ⟨27592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17844,.truncation 4⟩, ⟨23636,.truncation 2⟩, ⟨24819,.neighbor⟩, ⟨24991,.truncation 2⟩, ⟨31165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20289,.truncation 3⟩, ⟨21420,.neighbor⟩, ⟨27205,.truncation 1⟩, ⟨27592,.neighbor⟩, ⟨28392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17844,.truncation 4⟩, ⟨23636,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20274,.truncation 3⟩, ⟨20275,.neighbor⟩, ⟨20276,.truncation 3⟩, ⟨20281,.neighbor⟩, ⟨20282,.truncation 3⟩, ⟨20283,.neighbor⟩, ⟨20284,.truncation 3⟩, ⟨21420,.neighbor⟩, ⟨27205,.truncation 1⟩, ⟨28392,.neighbor⟩, ⟨28562,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17843,.truncation 4⟩, ⟨23636,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32765,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20209,.truncation 3⟩, ⟨21420,.neighbor⟩, ⟨27205,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1405

namespace Stage1406

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17829,.truncation 4⟩, ⟨24807,.truncation 2⟩, ⟨24808,.quadratic (2863632212444629)⟩, ⟨24809,.quadratic (2863551548254728)⟩, ⟨24810,.quadratic (2863479771122616)⟩, ⟨24811,.quadratic (2863399245614454)⟩, ⟨24812,.quadratic (2863352937283851)⟩, ⟨24813,.quadratic (2863272606351678)⟩, ⟨24814,.quadratic (2863201614409099)⟩, ⟨24815,.quadratic (2863121423151894)⟩, ⟨24816,.quadratic (2863076421790756)⟩, ⟨24817,.quadratic (2862996425218772)⟩, ⟨24818,.quadratic (2862926543991542)⟩, ⟨24819,.quadratic (2862846525429808)⟩, ⟨24820,.quadratic (2862867055648303)⟩, ⟨24821,.quadratic (2862786978995635)⟩, ⟨24822,.quadratic (2862717149092943)⟩, ⟨24823,.quadratic (2862637213871024)⟩, ⟨24824,.quadratic (2862591240040101)⟩, ⟨24825,.quadratic (2862511498712893)⟩, ⟨24826,.quadratic (2862443345571938)⟩, ⟨24827,.quadratic (2862363747124082)⟩, ⟨24828,.quadratic (2862318150351875)⟩, ⟨24829,.quadratic (2862238745855137)⟩, ⟨24830,.quadratic (2862170823373158)⟩, ⟨24831,.quadratic (2862091399898935)⟩, ⟨24832,.quadratic (2862111491580949)⟩, ⟨24833,.quadratic (2862032008748986)⟩, ⟨24834,.quadratic (2861965031685799)⟩, ⟨24835,.quadratic (2861885693225620)⟩, ⟨24836,.quadratic (2861839120272658)⟩, ⟨24837,.quadratic (2861759974980832)⟩, ⟨24838,.quadratic (2861693795281628)⟩, ⟨24839,.quadratic (2861614795454023)⟩, ⟨24840,.quadratic (2861569540411749)⟩, ⟨24841,.quadratic (2861490733793012)⟩, ⟨24842,.quadratic (2861425680965436)⟩, ⟨24843,.quadratic (2861346857648892)⟩, ⟨24844,.quadratic (2861365569777622)⟩, ⟨24845,.quadratic (2861286684920667)⟩, ⟨24846,.quadratic (2861221691058055)⟩, ⟨24847,.quadratic (2861142953703979)⟩, ⟨24848,.quadratic (2861096720072619)⟩, ⟨24849,.quadratic (2861018174868807)⟩, ⟨24850,.quadratic (2860954878525183)⟩, ⟨24851,.quadratic (2860876482389143)⟩, ⟨24852,.quadratic (2860830628443088)⟩, ⟨24853,.quadratic (2860752423957608)⟩, ⟨24854,.quadratic (2860689365858835)⟩, ⟨24855,.quadratic (2860611147691763)⟩, ⟨24856,.quadratic (2860629416744218)⟩, ⟨24857,.quadratic (2860551134967281)⟩, ⟨24858,.quadratic (2860489036076237)⟩, ⟨24859,.quadratic (2860410905683139)⟩, ⟨24860,.quadratic (2860364067908697)⟩, ⟨24861,.quadratic (2860286127904514)⟩, ⟨24862,.quadratic (2860224839306728)⟩, ⟨24863,.quadratic (2860147051703908)⟩, ⟨24864,.quadratic (2860101543270077)⟩, ⟨24865,.quadratic (2860023946546221)⟩, ⟨24866,.quadratic (2859963795884076)⟩, ⟨24867,.quadratic (2859886187682393)⟩, ⟨24868,.quadratic (2859903062524743)⟩, ⟨24869,.quadratic (2859825388643182)⟩, ⟨24870,.quadratic (2859765301933910)⟩, ⟨24871,.quadratic (2859687782523580)⟩, ⟨24872,.quadratic (2859641288562178)⟩, ⟨24873,.quadratic (2859563958883823)⟩, ⟨24874,.quadratic (2859505591521819)⟩, ⟨24875,.quadratic (2859428417583024)⟩, ⟨24876,.quadratic (2859382305658806)⟩, ⟨24877,.quadratic (2859305321003993)⟩, ⟨24878,.quadratic (2859247203904518)⟩, ⟨24879,.quadratic (2859170210452313)⟩, ⟨24880,.quadratic (2859186638074458)⟩, ⟨24881,.quadratic (2859109577393839)⟩, ⟨24882,.quadratic (2859052428308486)⟩, ⟨24883,.quadratic (2858975524986738)⟩, ⟨24884,.quadratic (2858928421505362)⟩, ⟨24885,.quadratic (2858851706782383)⟩, ⟨24886,.quadratic (2858795379312614)⟩, ⟨24887,.quadratic (2858718822566891)⟩, ⟨24888,.quadratic (2858673059490771)⟩, ⟨24889,.quadratic (2858596691741049)⟩, ⟨24890,.quadratic (2858541525739638)⟩, ⟨24891,.quadratic (2858465150799365)⟩, ⟨24892,.quadratic (2858480170169026)⟩, ⟨24893,.quadratic (2858403726631549)⟩, ⟨24894,.quadratic (2858348626083865)⟩, ⟨24895,.quadratic (2858272341450793)⟩, ⟨24896,.quadratic (2858225583704899)⟩, ⟨24897,.quadratic (2858149487602318)⟩, ⟨24898,.quadratic (2858096120081149)⟩, ⟨24899,.quadratic (2858020184086759)⟩, ⟨24900,.quadratic (2857973810145426)⟩, ⟨24901,.quadratic (2857898062658484)⟩, ⟨24902,.quadratic (2857844955482467)⟩, ⟨24903,.quadratic (2857769202266125)⟩, ⟨24904,.quadratic (2857783769490277)⟩, ⟨24905,.quadratic (2857707946920861)⟩, ⟨24906,.quadratic (2857655818544964)⟩, ⟨24907,.quadratic (2857580157474264)⟩, ⟨24908,.quadratic (2857532783281589)⟩, ⟨24909,.quadratic (2857457310056757)⟩, ⟨24910,.quadratic (2857406016070421)⟩, ⟨24911,.quadratic (2857330705720234)⟩, ⟨24912,.quadratic (2857284682786483)⟩, ⟨24913,.quadratic (2857209560555415)⟩, ⟨24914,.quadratic (2857159438401377)⟩, ⟨24915,.quadratic (2857084313346276)⟩, ⟨24916,.quadratic (2857097457586652)⟩, ⟨24917,.quadratic (2857022261722136)⟩, ⟨24918,.quadratic (2856972215095396)⟩, ⟨24919,.quadratic (2856897183162633)⟩, ⟨24920,.quadratic (2856850158951672)⟩, ⟨24921,.quadratic (2856775314526816)⟩, ⟨24922,.quadratic (2856727024399576)⟩, ⟨24923,.quadratic (2856652345090497)⟩, ⟨24924,.quadratic (2856605707251289)⟩, ⟨24925,.quadratic (2856531215921069)⟩, ⟨24926,.quadratic (2856483193483504)⟩, ⟨24927,.quadratic (2856408699055788)⟩, ⟨24928,.quadratic (2856421384363264)⟩, ⟨24929,.quadratic (2856346818591698)⟩, ⟨24930,.quadratic (2856299789223790)⟩, ⟨24931,.quadratic (2856225389187523)⟩, ⟨24932,.quadratic (2856177742688858)⟩, ⟨24933,.quadratic (2856103530231264)⟩, ⟨24934,.quadratic (2856057345870635)⟩, ⟨24935,.quadratic (2855983299585100)⟩, ⟨24936,.quadratic (2855937015398456)⟩, ⟨24937,.quadratic (2855863157616863)⟩, ⟨24938,.quadratic (2855818166381046)⟩, ⟨24939,.quadratic (2855744306489754)⟩, ⟨24940,.quadratic (2855755553458300)⟩, ⟨24941,.quadratic (2855681621490910)⟩, ⟨24942,.quadratic (2855636704275086)⟩, ⟨24943,.quadratic (2855562939210251)⟩, ⟨24944,.quadratic (2855515643155294)⟩, ⟨24945,.quadratic (2855442065804259)⟩, ⟨24946,.quadratic (2855398922982536)⟩, ⟨24947,.quadratic (2855325513756709)⟩, ⟨24948,.quadratic (2855278605483862)⟩, ⟨24949,.quadratic (2855205383806739)⟩, ⟨24950,.quadratic (2855162519707452)⟩, ⟨24951,.quadratic (2855089297804289)⟩, ⟨24952,.quadratic (2855100078453059)⟩, ⟨24953,.quadratic (2855026783256325)⟩, ⟨24954,.quadratic (2854984921905609)⟩, ⟨24955,.quadratic (2854911796685110)⟩, ⟨24956,.quadratic (2854863870586677)⟩, ⟨24957,.quadratic (2854790932035118)⟩, ⟨24958,.quadratic (2854749927578265)⟩, ⟨24959,.quadratic (2854677160119161)⟩, ⟨24960,.quadratic (2854630606925721)⟩, ⟨24961,.quadratic (2854558026510070)⟩, ⟨24962,.quadratic (2854518235679152)⟩, ⟨24963,.quadratic (2854445657900325)⟩, ⟨24964,.quadratic (2854454984950792)⟩, ⟨24965,.quadratic (2854382331809641)⟩, ⟨24966,.quadratic (2854342618918734)⟩, ⟨24967,.quadratic (2854270139317557)⟩, ⟨24968,.quadratic (2854222566291880)⟩, ⟨24969,.quadratic (2854150272009197)⟩, ⟨24970,.quadratic (2854112352756744)⟩, ⟨24971,.quadratic (2854040233599478)⟩, ⟨24972,.quadratic (2853993051235953)⟩, ⟨24973,.quadratic (2853921117539450)⟩, ⟨24974,.quadratic (2853883488198304)⟩, ⟨24975,.quadratic (2853811559881110)⟩, ⟨24976,.quadratic (2853820416130343)⟩, ⟨24977,.quadratic (2853748410666315)⟩, ⟨24978,.quadratic (2853711793960679)⟩, ⟨24979,.quadratic (2853639965309975)⟩, ⟨24980,.quadratic (2853591757403433)⟩, ⟨24981,.quadratic (2853520113534809)⟩, ⟨24982,.quadratic (2853484366720246)⟩, ⟨30361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21406,.truncation 3⟩, ⟨27584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17828,.truncation 4⟩, ⟨23624,.truncation 2⟩, ⟨24807,.neighbor⟩, ⟨24983,.truncation 2⟩, ⟨31161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20273,.truncation 3⟩, ⟨21406,.neighbor⟩, ⟨27197,.truncation 1⟩, ⟨27584,.neighbor⟩, ⟨28384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17827,.truncation 4⟩, ⟨23624,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20261,.truncation 3⟩, ⟨20262,.neighbor⟩, ⟨20263,.truncation 3⟩, ⟨20265,.neighbor⟩, ⟨20269,.truncation 3⟩, ⟨21406,.neighbor⟩, ⟨27197,.truncation 1⟩, ⟨28384,.neighbor⟩, ⟨28556,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17826,.truncation 4⟩, ⟨23624,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32761,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20193,.truncation 3⟩, ⟨21406,.neighbor⟩, ⟨27197,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1406

private def plans : List Plan := [⟨Stage1405.overrides,Stage1405.pieces⟩, ⟨Stage1406.overrides,Stage1406.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1406 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3573 (ordinaryHeadBands% 3573,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1404 Rebate800OrdinaryScanReads1402To1404.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1404<headSlot k) (high : headSlot k≤1406) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1405 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1406 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1405=3573 by decide +kernel] at lower
  rw [show firstHeadScore 1406=3577 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3573≤k := lower.trans starts
  have beforeEnd : k<3585 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1404 1406
    Rebate800OrdinaryScanReads1402To1404.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1404To1406

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1406To1408

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1407

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17811,.truncation 4⟩, ⟨24795,.truncation 2⟩, ⟨24796,.quadratic (2864273667060689)⟩, ⟨24797,.quadratic (2864192923337417)⟩, ⟨24798,.quadratic (2864119716128008)⟩, ⟨24799,.quadratic (2864039109147982)⟩, ⟨24800,.quadratic (2863993901122564)⟩, ⟨24801,.quadratic (2863913489493174)⟩, ⟨24802,.quadratic (2863841065790451)⟩, ⟨24803,.quadratic (2863760791704349)⟩, ⟨24804,.quadratic (2863716886790559)⟩, ⟨24805,.quadratic (2863636808440457)⟩, ⟨24806,.quadratic (2863565482046849)⟩, ⟨24807,.quadratic (2863485380477650)⟩, ⟨24808,.quadratic (2863507784606236)⟩, ⟨24809,.quadratic (2863427626632466)⟩, ⟨24810,.quadratic (2863356356108361)⟩, ⟨24811,.quadratic (2863276337369294)⟩, ⟨24812,.quadratic (2863231466627483)⟩, ⟨24813,.quadratic (2863151642908976)⟩, ⟨24814,.quadratic (2863082041368401)⟩, ⟨24815,.quadratic (2863002358193696)⟩, ⟨24816,.quadratic (2862957864938617)⟩, ⟨24817,.quadratic (2862878376573122)⟩, ⟨24818,.quadratic (2862809004005764)⟩, ⟨24819,.quadratic (2862729494055390)⟩, ⟨24820,.quadratic (2862751466346458)⟩, ⟨24821,.quadratic (2862671898913686)⟩, ⟨24822,.quadratic (2862603462914850)⟩, ⟨24823,.quadratic (2862524037602753)⟩, ⟨24824,.quadratic (2862478573578189)⟩, ⟨24825,.quadratic (2862399342385667)⟩, ⟨24826,.quadratic (2862331699723796)⟩, ⟨24827,.quadratic (2862252611837333)⟩, ⟨24828,.quadratic (2862208462034241)⟩, ⟨24829,.quadratic (2862129568674928)⟩, ⟨24830,.quadratic (2862063046463753)⟩, ⟨24831,.quadratic (2861984134764960)⟩, ⟨24832,.quadratic (2862004737977132)⟩, ⟨24833,.quadratic (2861925767013070)⟩, ⟨24834,.quadratic (2861859302297335)⟩, ⟨24835,.quadratic (2861780476018322)⟩, ⟨24836,.quadratic (2861735354384794)⟩, ⟨24837,.quadratic (2861656721747327)⟩, ⟨24838,.quadratic (2861591946977467)⟩, ⟨24839,.quadratic (2861513460649367)⟩, ⟨24840,.quadratic (2861468718702564)⟩, ⟨24841,.quadratic (2861390425639250)⟩, ⟨24842,.quadratic (2861325887096674)⟩, ⟨24843,.quadratic (2861247577889082)⟩, ⟨24844,.quadratic (2861267746085238)⟩, ⟨24845,.quadratic (2861189375735971)⟩, ⟨24846,.quadratic (2861125789876118)⟩, ⟨24847,.quadratic (2861047568026681)⟩, ⟨24848,.quadratic (2861001849301473)⟩, ⟨24849,.quadratic (2860923819349785)⟩, ⟨24850,.quadratic (2860861038754657)⟩, ⟨24851,.quadratic (2860783158383310)⟩, ⟨24852,.quadratic (2860738765086512)⟩, ⟨24853,.quadratic (2860661076893438)⟩, ⟨24854,.quadratic (2860599431490516)⟩, ⟨24855,.quadratic (2860521730436158)⟩, ⟨24856,.quadratic (2860540516157202)⟩, ⟨24857,.quadratic (2860462751673867)⟩, ⟨24858,.quadratic (2860401170286435)⟩, ⟨24859,.quadratic (2860323557560261)⟩, ⟨24860,.quadratic (2860278185347855)⟩, ⟨24861,.quadratic (2860200763577255)⟩, ⟨24862,.quadratic (2860140887424248)⟩, ⟨24863,.quadratic (2860063618972692)⟩, ⟨24864,.quadratic (2860018629170610)⟩, ⟨24865,.quadratic (2859941551621825)⟩, ⟨24866,.quadratic (2859881920652766)⟩, ⟨24867,.quadratic (2859804832168597)⟩, ⟨24868,.quadratic (2859823177395701)⟩, ⟨24869,.quadratic (2859746023660506)⟩, ⟨24870,.quadratic (2859687360237653)⟩, ⟨24871,.quadratic (2859610361551197)⟩, ⟨24872,.quadratic (2859564387703673)⟩, ⟨24873,.quadratic (2859487578713104)⟩, ⟨24874,.quadratic (2859429732066678)⟩, ⟨24875,.quadratic (2859353079001907)⟩, ⟨24876,.quadratic (2859308441608034)⟩, ⟨24877,.quadratic (2859231978396545)⟩, ⟨24878,.quadratic (2859175286383714)⟩, ⟨24879,.quadratic (2859098814807603)⟩, ⟨24880,.quadratic (2859115763772162)⟩, ⟨24881,.quadratic (2859039225093953)⟩, ⟨24882,.quadratic (2858982598018394)⟩, ⟨24883,.quadratic (2858906216584084)⟩, ⟨24884,.quadratic (2858860591451893)⟩, ⟨24885,.quadratic (2858784399155337)⟩, ⟨24886,.quadratic (2858729500007235)⟩, ⟨24887,.quadratic (2858653465984291)⟩, ⟨24888,.quadratic (2858608225183203)⟩, ⟨24889,.quadratic (2858532380231748)⟩, ⟨24890,.quadratic (2858477737067246)⟩, ⟨24891,.quadratic (2858401885088238)⟩, ⟨24892,.quadratic (2858418387189317)⟩, ⟨24893,.quadratic (2858342467076737)⟩, ⟨24894,.quadratic (2858288797879950)⟩, ⟨24895,.quadratic (2858213037641684)⟩, ⟨24896,.quadratic (2858166803843614)⟩, ⟨24897,.quadratic (2858091232111517)⟩, ⟨24898,.quadratic (2858038389138638)⟩, ⟨24899,.quadratic (2857962978117196)⟩, ⟨24900,.quadratic (2857918091476857)⟩, ⟨24901,.quadratic (2857842869298971)⟩, ⟨24902,.quadratic (2857791199054771)⟩, ⟨24903,.quadratic (2857715972225267)⟩, ⟨24904,.quadratic (2857731065161310)⟩, ⟨24905,.quadratic (2857655768685767)⟩, ⟨24906,.quadratic (2857604166619815)⟩, ⟨24907,.quadratic (2857529032283503)⟩, ⟨24908,.quadratic (2857483150216088)⟩, ⟨24909,.quadratic (2857408204104587)⟩, ⟨24910,.quadratic (2857358348759565)⟩, ⟨24911,.quadratic (2857283566324952)⟩, ⟨24912,.quadratic (2857238070927023)⟩, ⟨24913,.quadratic (2857163476494650)⟩, ⟨24914,.quadratic (2857113882404509)⟩, ⟨24915,.quadratic (2857039285599718)⟩, ⟨24916,.quadratic (2857053926661722)⟩, ⟨24917,.quadratic (2856979259714965)⟩, ⟨24918,.quadratic (2856930658404134)⟩, ⟨24919,.quadratic (2856856155763833)⟩, ⟨24920,.quadratic (2856809660599642)⟩, ⟨24921,.quadratic (2856735345701706)⟩, ⟨24922,.quadratic (2856687585116085)⟩, ⟨24923,.quadratic (2856613435075761)⟩, ⟨24924,.quadratic (2856568298158302)⟩, ⟨24925,.quadratic (2856494336807421)⟩, ⟨24926,.quadratic (2856447763607412)⟩, ⟨24927,.quadratic (2856373799179625)⟩, ⟨24928,.quadratic (2856387014346462)⟩, ⟨24929,.quadratic (2856312979094820)⟩, ⟨24930,.quadratic (2856266480014689)⟩, ⟨24931,.quadratic (2856192610093183)⟩, ⟨24932,.quadratic (2856146468581946)⟩, ⟨24933,.quadratic (2856072787194524)⟩, ⟨24934,.quadratic (2856028052783606)⟩, ⟨24935,.quadratic (2855954537642993)⟩, ⟨24936,.quadratic (2855908784145541)⟩, ⟨24937,.quadratic (2855835457551659)⟩, ⟨24938,.quadratic (2855790997503286)⟩, ⟨24939,.quadratic (2855717668853711)⟩, ⟨24940,.quadratic (2855730424850987)⟩, ⟨24941,.quadratic (2855657024512317)⟩, ⟨24942,.quadratic (2855613563032376)⟩, ⟨24943,.quadratic (2855540330217695)⟩, ⟨24944,.quadratic (2855493566203282)⟩, ⟨24945,.quadratic (2855420521283380)⟩, ⟨24946,.quadratic (2855377911318923)⟩, ⟨24947,.quadratic (2855305035050051)⟩, ⟨24948,.quadratic (2855259640086855)⟩, ⟨24949,.quadratic (2855186951833039)⟩, ⟨24950,.quadratic (2855145548056401)⟩, ⟨24951,.quadratic (2855072860389562)⟩, ⟨24952,.quadratic (2855084175035070)⟩, ⟨24953,.quadratic (2855011414225631)⟩, ⟨24954,.quadratic (2854970087304923)⟩, ⟨24955,.quadratic (2854897496903413)⟩, ⟨24956,.quadratic (2854851088998749)⟩, ⟨24957,.quadratic (2854778685536474)⟩, ⟨24958,.quadratic (2854739145931336)⟩, ⟨24959,.quadratic (2854666914851169)⟩, ⟨24960,.quadratic (2854620897677969)⟩, ⟨24961,.quadratic (2854548853327267)⟩, ⟨24962,.quadratic (2854509598636794)⟩, ⟨24963,.quadratic (2854437557827639)⟩, ⟨24964,.quadratic (2854448408058303)⟩, ⟨24965,.quadratic (2854376292207675)⟩, ⟨24966,.quadratic (2854338047475503)⟩, ⟨24967,.quadratic (2854266106105160)⟩, ⟨24968,.quadratic (2854219071144965)⟩, ⟨24969,.quadratic (2854147315361781)⟩, ⟨24970,.quadratic (2854109934480753)⟩, ⟨24971,.quadratic (2854038354055528)⟩, ⟨24972,.quadratic (2853992699291742)⟩, ⟨30357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21392,.truncation 3⟩, ⟨27576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17810,.truncation 4⟩, ⟨23612,.truncation 2⟩, ⟨24795,.neighbor⟩, ⟨24973,.truncation 2⟩, ⟨31157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20257,.truncation 3⟩, ⟨21392,.neighbor⟩, ⟨27189,.truncation 1⟩, ⟨27576,.neighbor⟩, ⟨28376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17809,.truncation 4⟩, ⟨23612,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20256,.truncation 3⟩, ⟨21392,.neighbor⟩, ⟨27189,.truncation 1⟩, ⟨28376,.neighbor⟩, ⟨28552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17809,.truncation 4⟩, ⟨23612,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32757,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20177,.truncation 3⟩, ⟨21392,.neighbor⟩, ⟨27189,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1407

namespace Stage1408

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17792,.truncation 4⟩, ⟨24783,.truncation 2⟩, ⟨24784,.quadratic (2864914292170813)⟩, ⟨24785,.quadratic (2864833469033072)⟩, ⟨24786,.quadratic (2864758837050587)⟩, ⟨24787,.quadratic (2864678148232184)⟩, ⟨24788,.quadratic (2864634031485579)⟩, ⟨24789,.quadratic (2864553539047978)⟩, ⟨24790,.quadratic (2864479685217175)⟩, ⟨24791,.quadratic (2864399328408330)⟩, ⟨24792,.quadratic (2864356511174947)⟩, ⟨24793,.quadratic (2864276350800454)⟩, ⟨24794,.quadratic (2864203590598239)⟩, ⟨24795,.quadratic (2864123406577623)⟩, ⟨24796,.quadratic (2864147674928949)⟩, ⟨24797,.quadratic (2864067435874493)⟩, ⟨24798,.quadratic (2863994733756981)⟩, ⟨24799,.quadratic (2863914631984631)⟩, ⟨24800,.quadratic (2863870856086940)⟩, ⟨24801,.quadratic (2863790950073440)⟩, ⟨24802,.quadratic (2863719910223960)⟩, ⟨24803,.quadratic (2863640142666164)⟩, ⟨24804,.quadratic (2863596744345097)⟩, ⟨24805,.quadratic (2863517172575018)⟩, ⟨24806,.quadratic (2863446353248353)⟩, ⟨24807,.quadratic (2863366758760967)⟩, ⟨24808,.quadratic (2863390599734590)⟩, ⟨24809,.quadratic (2863310949407381)⟩, ⟨24810,.quadratic (2863241068701281)⟩, ⟨24811,.quadratic (2863161558318919)⟩, ⟨24812,.quadratic (2863117195881969)⟩, ⟨24813,.quadratic (2863037880720951)⟩, ⟨24814,.quadratic (2862968788139213)⟩, ⟨24815,.quadratic (2862889613893325)⟩, ⟨24816,.quadratic (2862846562002735)⟩, ⟨24817,.quadratic (2862767583159218)⟩, ⟨24818,.quadratic (2862699603846677)⟩, ⟨24819,.quadratic (2862620604174544)⟩, ⟨24820,.quadratic (2862643086643136)⟩, ⟨24821,.quadratic (2862564029708345)⟩, ⟨24822,.quadratic (2862496104707224)⟩, ⟨24823,.quadratic (2862417190189310)⟩, ⟨24824,.quadratic (2862373172163728)⟩, ⟨24825,.quadratic (2862294452306219)⟩, ⟨24826,.quadratic (2862228209233883)⟩, ⟨24827,.quadratic (2862149633254275)⟩, ⟨24828,.quadratic (2862105995061126)⟩, ⟨24829,.quadratic (2862027613742884)⟩, ⟨24830,.quadratic (2861961604099357)⟩, ⟨24831,.quadratic (2861883204907026)⟩, ⟨24832,.quadratic (2861905258700029)⟩, ⟨24833,.quadratic (2861826800764598)⟩, ⟨24834,.quadratic (2861761740401136)⟩, ⟨24835,.quadratic (2861683428069598)⟩, ⟨24836,.quadratic (2861638819815720)⟩, ⟨24837,.quadratic (2861560701051505)⟩, ⟨24838,.quadratic (2861496440803318)⟩, ⟨24839,.quadratic (2861418468782072)⟩, ⟨24840,.quadratic (2861375182065575)⟩, ⟨24841,.quadratic (2861297403699533)⟩, ⟨24842,.quadratic (2861234272171341)⟩, ⟨24843,.quadratic (2861156478535855)⟩, ⟨24844,.quadratic (2861177161824538)⟩, ⟨24845,.quadratic (2861099307021573)⟩, ⟨24846,.quadratic (2861036237142852)⟩, ⟨24847,.quadratic (2860958531377773)⟩, ⟨24848,.quadratic (2860914272650331)⟩, ⟨24849,.quadratic (2860836759384254)⟩, ⟨24850,.quadratic (2860775390889311)⟩, ⟨24851,.quadratic (2860698028062640)⟩, ⟨24852,.quadratic (2860654151822980)⟩, ⟨24853,.quadratic (2860576981205848)⟩, ⟨24854,.quadratic (2860515853841148)⟩, ⟨24855,.quadratic (2860438670896995)⟩, ⟨24856,.quadratic (2860458921512290)⟩, ⟨24857,.quadratic (2860381675702237)⟩, ⟨24858,.quadratic (2860321506219091)⟩, ⟨24859,.quadratic (2860244412955004)⟩, ⟨24860,.quadratic (2860199559552016)⟩, ⟨24861,.quadratic (2860122657151426)⟩, ⟨24862,.quadratic (2860063300588065)⟩, ⟨24863,.quadratic (2859986551824576)⟩, ⟨24864,.quadratic (2859943031310191)⟩, ⟨24865,.quadratic (2859866473793322)⟩, ⟨24866,.quadratic (2859808265007830)⟩, ⟨24867,.quadratic (2859731697182799)⟩, ⟨24868,.quadratic (2859750562529180)⟩, ⟨24869,.quadratic (2859673929510031)⟩, ⟨24870,.quadratic (2859615786912078)⟩, ⟨24871,.quadratic (2859539309061460)⟩, ⟨24872,.quadratic (2859494808507149)⟩, ⟨24873,.quadratic (2859418520895720)⟩, ⟨24874,.quadratic (2859362098223118)⟩, ⟨24875,.quadratic (2859285966896630)⟩, ⟨24876,.quadratic (2859241850625309)⟩, ⟨24877,.quadratic (2859165909162639)⟩, ⟨24878,.quadratic (2859109738920078)⟩, ⟨24879,.quadratic (2859033789096569)⟩, ⟨24880,.quadratic (2859052215296783)⟩, ⟨24881,.quadratic (2858976198823755)⟩, ⟨24882,.quadratic (2858920998920765)⟩, ⟨24883,.quadratic (2858845140331707)⟩, ⟨24884,.quadratic (2858800037546244)⟩, ⟨24885,.quadratic (2858724367980109)⟩, ⟨24886,.quadratic (2858669991787370)⟩, ⟨24887,.quadratic (2858594481064683)⟩, ⟨24888,.quadratic (2858550722247241)⟩, ⟨24889,.quadratic (2858475401032567)⟩, ⟨24890,.quadratic (2858422188555289)⟩, ⟨24891,.quadratic (2858346861264254)⟩, ⟨24892,.quadratic (2858363887487088)⟩, ⟨24893,.quadratic (2858288491973520)⟩, ⟨24894,.quadratic (2858235347597662)⟩, ⟨24895,.quadratic (2858160112597901)⟩, ⟨24896,.quadratic (2858115365255512)⟩, ⟨24897,.quadratic (2858040319000591)⟩, ⟨24898,.quadratic (2857988912008036)⟩, ⟨24899,.quadratic (2857914027543855)⟩, ⟨24900,.quadratic (2857869666958357)⟩, ⟨24901,.quadratic (2857794971174631)⟩, ⟨24902,.quadratic (2857743827433770)⟩, ⟨24903,.quadratic (2857669127498662)⟩, ⟨24904,.quadratic (2857685711565906)⟩, ⟨24905,.quadratic (2857610942412057)⟩, ⟨24906,.quadratic (2857560778235736)⟩, ⟨24907,.quadratic (2857486171955092)⟩, ⟨24908,.quadratic (2857440817647783)⟩, ⟨24909,.quadratic (2857366399683636)⟩, ⟨24910,.quadratic (2857317072716864)⟩, ⟨24911,.quadratic (2857242818513715)⟩, ⟨24912,.quadratic (2857198818918626)⟩, ⟨24913,.quadratic (2857124753473996)⟩, ⟨24914,.quadratic (2857076603638028)⟩, ⟨24915,.quadratic (2857002535899088)⟩, ⟨24916,.quadratic (2857017705646714)⟩, ⟨24917,.quadratic (2856943567972986)⟩, ⟨24918,.quadratic (2856895495967151)⟩, ⟨24919,.quadratic (2856821522330571)⟩, ⟨24920,.quadratic (2856776526799458)⟩, ⟨24921,.quadratic (2856702741804997)⟩, ⟨24922,.quadratic (2856656429234985)⟩, ⟨24923,.quadratic (2856582809004061)⟩, ⟨24924,.quadratic (2856538201819896)⟩, ⟨24925,.quadratic (2856464770841861)⟩, ⟨24926,.quadratic (2856418727760770)⟩, ⟨24927,.quadratic (2856345293403798)⟩, ⟨24928,.quadratic (2856360012266243)⟩, ⟨24929,.quadratic (2856286507773109)⟩, ⟨24930,.quadratic (2856241457510204)⟩, ⟨24931,.quadratic (2856168118584642)⟩, ⟨24932,.quadratic (2856122507627989)⟩, ⟨24933,.quadratic (2856049357258309)⟩, ⟨24934,.quadratic (2856005154062188)⟩, ⟨24935,.quadratic (2855932170061614)⟩, ⟨24936,.quadratic (2855887924575592)⟩, ⟨24937,.quadratic (2855815129794255)⟩, ⟨24938,.quadratic (2855772124736155)⟩, ⟨24939,.quadratic (2855699328555074)⟩, ⟨24940,.quadratic (2855712616811716)⟩, ⟨24941,.quadratic (2855639749208133)⟩, ⟨24942,.quadratic (2855596820697850)⟩, ⟨24943,.quadratic (2855524121039275)⟩, ⟨24944,.quadratic (2855478869586877)⟩, ⟨24945,.quadratic (2855406358395017)⟩, ⟨24946,.quadratic (2855365207848237)⟩, ⟨24947,.quadratic (2855292866057911)⟩, ⟨24948,.quadratic (2855248005407671)⟩, ⟨24949,.quadratic (2855175851541746)⟩, ⟨24950,.quadratic (2855134982265892)⟩, ⟨24951,.quadratic (2855062829805436)⟩, ⟨24952,.quadratic (2855075661944471)⟩, ⟨24953,.quadratic (2855003436422338)⟩, ⟨24954,.quadratic (2854963573533960)⟩, ⟨24955,.quadratic (2854891519780087)⟩, ⟨24956,.quadratic (2854845648360596)⟩, ⟨24957,.quadratic (2854773781521698)⟩, ⟨24958,.quadratic (2854734778600420)⟩, ⟨24959,.quadratic (2854663084643994)⟩, ⟨24960,.quadratic (2854618589711105)⟩, ⟨24961,.quadratic (2854547083080039)⟩, ⟨24962,.quadratic (2854509295768055)⟩, ⟨30353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21379,.truncation 3⟩, ⟨27568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17792,.truncation 4⟩, ⟨23600,.truncation 2⟩, ⟨24783,.neighbor⟩, ⟨24963,.truncation 2⟩, ⟨31153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20241,.truncation 3⟩, ⟨21379,.neighbor⟩, ⟨27181,.truncation 1⟩, ⟨27568,.neighbor⟩, ⟨28368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17791,.truncation 4⟩, ⟨23600,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20240,.truncation 3⟩, ⟨21379,.neighbor⟩, ⟨27181,.truncation 1⟩, ⟨28368,.neighbor⟩, ⟨28546,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17791,.truncation 4⟩, ⟨23600,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32753,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20161,.truncation 3⟩, ⟨21379,.neighbor⟩, ⟨27181,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1408

private def plans : List Plan := [⟨Stage1407.overrides,Stage1407.pieces⟩, ⟨Stage1408.overrides,Stage1408.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1408 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3581 (ordinaryHeadBands% 3581,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1406 Rebate800OrdinaryScanReads1404To1406.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1406<headSlot k) (high : headSlot k≤1408) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1407 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1408 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1407=3581 by decide +kernel] at lower
  rw [show firstHeadScore 1408=3585 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3581≤k := lower.trans starts
  have beforeEnd : k<3593 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1406 1408
    Rebate800OrdinaryScanReads1404To1406.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1406To1408

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1408To1410

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1409

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17776,.truncation 4⟩, ⟨24771,.truncation 2⟩, ⟨24772,.quadratic (2865554074891007)⟩, ⟨24773,.quadratic (2865473173070470)⟩, ⟨24774,.quadratic (2865397130830739)⟩, ⟨24775,.quadratic (2865316361644282)⟩, ⟨24776,.quadratic (2865273328474207)⟩, ⟨24777,.quadratic (2865192756284204)⟩, ⟨24778,.quadratic (2865117485735654)⟩, ⟨24779,.quadratic (2865037047099016)⟩, ⟨24780,.quadratic (2864995309866603)⟩, ⟨24781,.quadratic (2864915068740954)⟩, ⟨24782,.quadratic (2864840886597384)⟩, ⟨24783,.quadratic (2864760619769968)⟩, ⟨24784,.quadratic (2864786738883887)⟩, ⟨24785,.quadratic (2864706418767010)⟩, ⟨24786,.quadratic (2864632290347739)⟩, ⟨24787,.quadratic (2864552105183893)⟩, ⟨24788,.quadratic (2864509415335714)⟩, ⟨24789,.quadratic (2864429426948370)⟩, ⟨24790,.quadratic (2864356957252725)⟩, ⟨24791,.quadratic (2864277105505369)⟩, ⟨24792,.quadratic (2864234793236484)⟩, ⟨24793,.quadratic (2864155137841224)⟩, ⟨24794,.quadratic (2864082883002341)⟩, ⟨24795,.quadratic (2864003204544886)⟩, ⟨24796,.quadratic (2864028904324007)⟩, ⟨24797,.quadratic (2863949171248623)⟩, ⟨24798,.quadratic (2863877852463182)⟩, ⟨24799,.quadratic (2863798257530806)⟩, ⟨24800,.quadratic (2863754988520382)⟩, ⟨24801,.quadratic (2863675589518887)⟩, ⟨24802,.quadratic (2863605057137159)⟩, ⟨24803,.quadratic (2863525796935219)⟩, ⟨24804,.quadratic (2863483834620941)⟩, ⟨24805,.quadratic (2863404770847599)⟩, ⟨24806,.quadratic (2863335340653719)⟩, ⟨24807,.quadratic (2863256254839472)⟩, ⟨24808,.quadratic (2863280604451302)⟩, ⟨24809,.quadratic (2863201462983086)⟩, ⟨24810,.quadratic (2863132091573625)⟩, ⟨24811,.quadratic (2863053090488125)⟩, ⟨24812,.quadratic (2863010168746220)⟩, ⟨24813,.quadratic (2862931363469741)⟩, ⟨24814,.quadratic (2862863663675036)⟩, ⟨24815,.quadratic (2862784999939275)⟩, ⟨24816,.quadratic (2862742458301266)⟩, ⟨24817,.quadratic (2862663990152849)⟩, ⟨24818,.quadratic (2862596522148316)⟩, ⟨24819,.quadratic (2862518033401949)⟩, ⟨24820,.quadratic (2862541960906220)⟩, ⟨24821,.quadratic (2862463415479240)⟩, ⟨24822,.quadratic (2862396889297107)⟩, ⟨24823,.quadratic (2862318487010379)⟩, ⟨24824,.quadratic (2862274980904228)⟩, ⟨24825,.quadratic (2862196773461320)⟩, ⟨24826,.quadratic (2862131043374534)⟩, ⟨24827,.quadratic (2862052980348812)⟩, ⟨24828,.quadratic (2862010791973630)⟩, ⟨24829,.quadratic (2861932924001017)⟩, ⟨24830,.quadratic (2861868317952315)⟩, ⟨24831,.quadratic (2861790432904341)⟩, ⟨24832,.quadratic (2861813000291453)⟩, ⟨24833,.quadratic (2861735056418482)⟩, ⟨24834,.quadratic (2861670510585386)⟩, ⟨24835,.quadratic (2861592712628728)⟩, ⟨24836,.quadratic (2861549558741567)⟩, ⟨24837,.quadratic (2861471954968181)⟩, ⟨24838,.quadratic (2861409100971806)⟩, ⟨24839,.quadratic (2861331644841296)⟩, ⟨24840,.quadratic (2861288873620307)⟩, ⟨24841,.quadratic (2861211611193084)⟩, ⟨24842,.quadratic (2861148996050166)⟩, ⟨24843,.quadratic (2861071718930513)⟩, ⟨24844,.quadratic (2861093861551667)⟩, ⟨24845,.quadratic (2861016523715996)⟩, ⟨24846,.quadratic (2860954865472414)⟩, ⟨24847,.quadratic (2860877677693813)⟩, ⟨24848,.quadratic (2860833936413466)⟩, ⟨24849,.quadratic (2860756941162249)⟩, ⟨24850,.quadratic (2860696091162065)⟩, ⟨24851,.quadratic (2860619246756160)⟩, ⟨24852,.quadratic (2860576834531713)⟩, ⟨24853,.quadratic (2860500182782075)⟩, ⟨24854,.quadratic (2860440466222373)⟩, ⟨24855,.quadratic (2860363802710449)⟩, ⟨24856,.quadratic (2860384572100165)⟩, ⟨24857,.quadratic (2860307845546137)⟩, ⟨24858,.quadratic (2860248195558660)⟩, ⟨24859,.quadratic (2860171621918612)⟩, ⟨24860,.quadratic (2860128236749314)⟩, ⟨24861,.quadratic (2860051854408992)⟩, ⟨24862,.quadratic (2859993919132068)⟩, ⟨24863,.quadratic (2859917690989173)⟩, ⟨24864,.quadratic (2859874690422361)⟩, ⟨24865,.quadratic (2859798653557559)⟩, ⟨24866,.quadratic (2859740965493421)⟩, ⟨24867,.quadratic (2859664918367205)⟩, ⟨24868,.quadratic (2859685255724967)⟩, ⟨24869,.quadratic (2859609143831953)⟩, ⟨24870,.quadratic (2859552423962085)⟩, ⟨24871,.quadratic (2859476467714749)⟩, ⟨24872,.quadratic (2859432488237897)⟩, ⟨24873,.quadratic (2859356722154673)⟩, ⟨24874,.quadratic (2859300821115295)⟩, ⟨24875,.quadratic (2859225211664146)⟩, ⟨24876,.quadratic (2859182571634170)⟩, ⟨24877,.quadratic (2859107152309044)⟩, ⟨24878,.quadratic (2859052408347934)⟩, ⟨24879,.quadratic (2858976981707414)⟩, ⟨24880,.quadratic (2858995930577777)⟩, ⟨24881,.quadratic (2858920437146624)⟩, ⟨24882,.quadratic (2858865760548345)⟩, ⟨24883,.quadratic (2858790425552581)⟩, ⟨24884,.quadratic (2858746803854855)⟩, ⟨24885,.quadratic (2858671658253423)⟩, ⟨24886,.quadratic (2858618712008453)⟩, ⟨24887,.quadratic (2858543726238380)⟩, ⟨24888,.quadratic (2858500491771929)⟩, ⟨24889,.quadratic (2858425695324219)⟩, ⟨24890,.quadratic (2858373007734082)⟩, ⟨24891,.quadratic (2858298205852158)⟩, ⟨24892,.quadratic (2858316717800494)⟩, ⟨24893,.quadratic (2858241848063761)⟩, ⟨24894,.quadratic (2858190138845932)⟩, ⟨24895,.quadratic (2858115430562657)⟩, ⟨24896,.quadratic (2858071209358917)⟩, ⟨24897,.quadratic (2857996689706143)⟩, ⟨24898,.quadratic (2857945809482544)⟩, ⟨24899,.quadratic (2857871452052983)⟩, ⟨24900,.quadratic (2857828581747102)⟩, ⟨24901,.quadratic (2857754413632928)⟩, ⟨24902,.quadratic (2857704707079869)⟩, ⟨24903,.quadratic (2857630535181127)⟩, ⟨24904,.quadratic (2857647647070863)⟩, ⟨24905,.quadratic (2857573406134181)⟩, ⟨24906,.quadratic (2857523770297539)⟩, ⟨24907,.quadratic (2857449692022713)⟩, ⟨24908,.quadratic (2857405832078787)⟩, ⟨24909,.quadratic (2857331942848987)⟩, ⟨24910,.quadratic (2857284058879362)⟩, ⟨24911,.quadratic (2857210333477211)⟩, ⟨24912,.quadratic (2857166862364700)⟩, ⟨24913,.quadratic (2857093326117624)⟩, ⟨24914,.quadratic (2857045705391756)⟩, ⟨24915,.quadratic (2856972166466898)⟩, ⟨24916,.quadratic (2856988834639359)⟩, ⟨24917,.quadratic (2856915226722281)⟩, ⟨24918,.quadratic (2856868601539250)⟩, ⟨24919,.quadratic (2856795157667958)⟩, ⟨24920,.quadratic (2856750691667181)⟩, ⟨24921,.quadratic (2856677436734702)⟩, ⟨24922,.quadratic (2856631654177889)⟩, ⟨24923,.quadratic (2856558563869573)⟩, ⟨24924,.quadratic (2856515459160736)⟩, ⟨24925,.quadratic (2856442558771508)⟩, ⟨24926,.quadratic (2856397963510754)⟩, ⟨24927,.quadratic (2856325060047971)⟩, ⟨24928,.quadratic (2856340309539615)⟩, ⟨24929,.quadratic (2856267336247775)⟩, ⟨24930,.quadratic (2856222817485255)⟩, ⟨24931,.quadratic (2856150009918252)⟩, ⟨24932,.quadratic (2856105906102060)⟩, ⟨24933,.quadratic (2856033287848198)⟩, ⟨24934,.quadratic (2855990538725080)⟩, ⟨24935,.quadratic (2855918087391506)⟩, ⟨24936,.quadratic (2855874374511368)⟩, ⟨24937,.quadratic (2855802112769290)⟩, ⟨24938,.quadratic (2855759640810610)⟩, ⟨24939,.quadratic (2855687378027927)⟩, ⟨24940,.quadratic (2855702178069831)⟩, ⟨24941,.quadratic (2855629844194788)⟩, ⟨24942,.quadratic (2855588374140242)⟩, ⟨24943,.quadratic (2855516209346470)⟩, ⟨24944,.quadratic (2855471492604008)⟩, ⟨24945,.quadratic (2855399515997945)⟩, ⟨24946,.quadratic (2855358900170483)⟩, ⟨24947,.quadratic (2855287093855205)⟩, ⟨24948,.quadratic (2855243750066906)⟩, ⟨24949,.quadratic (2855172132045690)⟩, ⟨24950,.quadratic (2855132726308733)⟩, ⟨24951,.quadratic (2855061110649319)⟩, ⟨24952,.quadratic (2855074479434319)⟩, ⟨24953,.quadratic (2855002790963705)⟩, ⟨24954,.quadratic (2854963465017690)⟩, ⟨30349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21366,.truncation 3⟩, ⟨27560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17775,.truncation 4⟩, ⟨23588,.truncation 2⟩, ⟨24771,.neighbor⟩, ⟨24954,.truncation 2⟩, ⟨31149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20226,.truncation 3⟩, ⟨21366,.neighbor⟩, ⟨27173,.truncation 1⟩, ⟨27560,.neighbor⟩, ⟨28360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17774,.truncation 4⟩, ⟨23588,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20225,.truncation 3⟩, ⟨21366,.neighbor⟩, ⟨27173,.truncation 1⟩, ⟨28360,.neighbor⟩, ⟨28539,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17774,.truncation 4⟩, ⟨23588,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32749,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20146,.truncation 3⟩, ⟨21366,.neighbor⟩, ⟨27173,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1409

namespace Stage1410

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17758,.truncation 4⟩, ⟨24759,.truncation 2⟩, ⟨24760,.quadratic (2866193008243069)⟩, ⟨24761,.quadratic (2866112028029760)⟩, ⟨24762,.quadratic (2866034589235365)⟩, ⟨24763,.quadratic (2865953740467688)⟩, ⟨24764,.quadratic (2865911782747649)⟩, ⟨24765,.quadratic (2865831131477040)⟩, ⟨24766,.quadratic (2865754460841594)⟩, ⟨24767,.quadratic (2865673941444769)⟩, ⟨24768,.quadratic (2865633275950720)⟩, ⟨24769,.quadratic (2865552954678099)⟩, ⟨24770,.quadratic (2865477362146684)⟩, ⟨24771,.quadratic (2865397013747616)⟩, ⟨24772,.quadratic (2865424969713786)⟩, ⟨24773,.quadratic (2865344569630597)⟩, ⟨24774,.quadratic (2865269029496175)⟩, ⟨24775,.quadratic (2865188762340788)⟩, ⟨24776,.quadratic (2865147150904770)⟩, ⟨24777,.quadratic (2865067081170761)⟩, ⟨24778,.quadratic (2864993188174219)⟩, ⟨24779,.quadratic (2864913252933830)⟩, ⟨24780,.quadratic (2864872019244659)⟩, ⟨24781,.quadratic (2864792281472828)⟩, ⟨24782,.quadratic (2864718603164439)⟩, ⟨24783,.quadratic (2864638840356874)⟩, ⟨24784,.quadratic (2864666385619130)⟩, ⟨24785,.quadratic (2864586569863923)⟩, ⟨24786,.quadratic (2864513824875211)⟩, ⟨24787,.quadratic (2864434145128726)⟩, ⟨24788,.quadratic (2864391960579685)⟩, ⟨24789,.quadratic (2864312477535788)⟩, ⟨24790,.quadratic (2864240513662337)⟩, ⟨24791,.quadratic (2864161167791267)⟩, ⟨24792,.quadratic (2864120286217701)⟩, ⟨24793,.quadratic (2864041137234251)⟩, ⟨24794,.quadratic (2863970265154920)⟩, ⟨24795,.quadratic (2863891093812178)⟩, ⟨24796,.quadratic (2863917300678257)⟩, ⟨24797,.quadratic (2863838074966021)⟩, ⟨24798,.quadratic (2863767263947744)⟩, ⟨24799,.quadratic (2863688176689176)⟩, ⟨24800,.quadratic (2863646342988722)⟩, ⟨24801,.quadratic (2863567452286486)⟩, ⟨24802,.quadratic (2863498308397911)⟩, ⟨24803,.quadratic (2863419557237687)⟩, ⟨24804,.quadratic (2863378103932795)⟩, ⟨24805,.quadratic (2863299549382041)⟩, ⟨24806,.quadratic (2863230629003026)⟩, ⟨24807,.quadratic (2863152052719112)⟩, ⟨24808,.quadratic (2863177842068144)⟩, ⟨24809,.quadratic (2863099210682800)⟩, ⟨24810,.quadratic (2863031231391336)⟩, ⟨24811,.quadratic (2862952740948638)⟩, ⟨24812,.quadratic (2862910329540774)⟩, ⟨24813,.quadratic (2862832035133656)⟩, ⟨24814,.quadratic (2862764846867901)⟩, ⟨24815,.quadratic (2862686694383778)⟩, ⟨24816,.quadratic (2862645597054451)⟩, ⟨24817,.quadratic (2862567640788267)⟩, ⟨24818,.quadratic (2862501571036304)⟩, ⟨24819,.quadratic (2862423594968925)⟩, ⟨24820,.quadratic (2862448034677192)⟩, ⟨24821,.quadratic (2862370001982803)⟩, ⟨24822,.quadratic (2862303989023480)⟩, ⟨24823,.quadratic (2862226099889153)⟩, ⟨24824,.quadratic (2862184042775764)⟩, ⟨24825,.quadratic (2862106348868925)⟩, ⟨24826,.quadratic (2862042021399045)⟩, ⟨24827,.quadratic (2861964472586836)⟩, ⟨24828,.quadratic (2861922797993177)⟩, ⟨24829,.quadratic (2861845444377776)⟩, ⟨24830,.quadratic (2861781353093081)⟩, ⟨24831,.quadratic (2861703982740431)⟩, ⟨24832,.quadratic (2861728003854125)⟩, ⟨24833,.quadratic (2861650575365332)⟩, ⟨24834,.quadratic (2861587435199392)⟩, ⟨24835,.quadratic (2861510153565262)⟩, ⟨24836,.quadratic (2861467515561992)⟩, ⟨24837,.quadratic (2861390428010342)⟩, ⟨24838,.quadratic (2861328090933287)⟩, ⟨24839,.quadratic (2861251151761680)⟩, ⟨24840,.quadratic (2861209839216652)⟩, ⟨24841,.quadratic (2861133094196547)⟩, ⟨24842,.quadratic (2861071890152619)⟩, ⟨24843,.quadratic (2860995131330461)⟩, ⟨24844,.quadratic (2861017791577049)⟩, ⟨24845,.quadratic (2860940971951640)⟩, ⟨24846,.quadratic (2860879832101193)⟩, ⟨24847,.quadratic (2860803162715709)⟩, ⟨24848,.quadratic (2860760884366744)⟩, ⟨24849,.quadratic (2860684407870933)⟩, ⟨24850,.quadratic (2860624967593197)⟩, ⟨24851,.quadratic (2860548642557075)⟩, ⟨24852,.quadratic (2860506749114389)⟩, ⟨24853,.quadratic (2860430616651094)⟩, ⟨24854,.quadratic (2860371419697674)⟩, ⟨24855,.quadratic (2860295275773546)⟩, ⟨24856,.quadratic (2860317512173389)⟩, ⟨24857,.quadratic (2860241305617520)⟩, ⟨24858,.quadratic (2860183075813863)⟩, ⟨24859,.quadratic (2860107022659000)⟩, ⟨24860,.quadratic (2860064157220482)⟩, ⟨24861,.quadratic (2859988295281667)⟩, ⟨24862,.quadratic (2859930880489521)⟩, ⟨24863,.quadratic (2859855172913013)⟩, ⟨24864,.quadratic (2859813643257418)⟩, ⟨24865,.quadratic (2859738127300450)⟩, ⟨24866,.quadratic (2859681860827948)⟩, ⟨24867,.quadratic (2859606335428852)⟩, ⟨24868,.quadratic (2859627193937270)⟩, ⟨24869,.quadratic (2859551603506877)⟩, ⟨24870,.quadratic (2859495405390123)⟩, ⟨24871,.quadratic (2859419971357316)⟩, ⟨24872,.quadratic (2859377467386058)⟩, ⟨24873,.quadratic (2859302223753046)⟩, ⟨24874,.quadratic (2859247748341355)⟩, ⟨24875,.quadratic (2859172662366769)⟩, ⟨24876,.quadratic (2859130545181666)⟩, ⟨24877,.quadratic (2859055649127557)⟩, ⟨24878,.quadratic (2859001428744268)⟩, ⟨24879,.quadratic (2858926525963428)⟩, ⟨24880,.quadratic (2858946955088421)⟩, ⟨24881,.quadratic (2858871985791431)⟩, ⟨24882,.quadratic (2858818738202556)⟩, ⟨24883,.quadratic (2858743928330999)⟩, ⟨24884,.quadratic (2858700831327568)⟩, ⟨24885,.quadratic (2858626210793997)⟩, ⟨24886,.quadratic (2858573789630925)⟩, ⟨24887,.quadratic (2858499329431251)⟩, ⟨24888,.quadratic (2858457579708859)⟩, ⟨24889,.quadratic (2858383309247245)⟩, ⟨24890,.quadratic (2858332056071837)⟩, ⟨24891,.quadratic (2858257781047582)⟩, ⟨24892,.quadratic (2858276819360132)⟩, ⟨24893,.quadratic (2858202476574645)⟩, ⟨24894,.quadratic (2858151294440709)⟩, ⟨24895,.quadratic (2858077113174988)⟩, ⟨24896,.quadratic (2858034381244806)⟩, ⟨24897,.quadratic (2857960389332671)⟩, ⟨24898,.quadratic (2857910945249720)⟩, ⟨24899,.quadratic (2857837115632645)⟩, ⟨24900,.quadratic (2857794772791366)⟩, ⟨24901,.quadratic (2857721132643487)⟩, ⟨24902,.quadratic (2857671954196425)⟩, ⟨24903,.quadratic (2857598310041554)⟩, ⟨24904,.quadratic (2857616915020581)⟩, ⟨24905,.quadratic (2857543202744744)⟩, ⟨24906,.quadratic (2857495008696887)⟩, ⟨24907,.quadratic (2857421459035199)⟩, ⟨24908,.quadratic (2857378127450214)⟩, ⟨24909,.quadratic (2857304767273266)⟩, ⟨24910,.quadratic (2857257412247442)⟩, ⟨24911,.quadratic (2857184215617638)⟩, ⟨24912,.quadratic (2857142241652477)⟩, ⟨24913,.quadratic (2857069234853670)⟩, ⟨24914,.quadratic (2857023059827908)⟩, ⟨24915,.quadratic (2856950050521823)⟩, ⟨24916,.quadratic (2856967248092418)⟩, ⟨24917,.quadratic (2856894170069966)⟩, ⟨24918,.quadratic (2856848074929235)⟩, ⟨24919,.quadratic (2856775160881424)⟩, ⟨24920,.quadratic (2856732196351935)⟩, ⟨24921,.quadratic (2856659472193120)⟩, ⟨24922,.quadratic (2856615136724568)⟩, ⟨24923,.quadratic (2856542577529961)⟩, ⟨24924,.quadratic (2856500003670221)⟩, ⟨24925,.quadratic (2856427634786655)⟩, ⟨24926,.quadratic (2856383571139847)⟩, ⟨24927,.quadratic (2856311199235963)⟩, ⟨24928,.quadratic (2856327955132015)⟩, ⟨24929,.quadratic (2856255514261316)⟩, ⟨24930,.quadratic (2856212448679275)⟩, ⟨24931,.quadratic (2856140174022767)⟩, ⟨24932,.quadratic (2856096603129164)⟩, ⟨24933,.quadratic (2856024517916782)⟩, ⟨24934,.quadratic (2855982301965263)⟩, ⟨24935,.quadratic (2855910384417826)⟩, ⟨24936,.quadratic (2855868182634398)⟩, ⟨24937,.quadratic (2855796454820394)⟩, ⟨24938,.quadratic (2855755440510375)⟩, ⟨24939,.quadratic (2855683712861996)⟩, ⟨24940,.quadratic (2855699048078568)⟩, ⟨24941,.quadratic (2855627249347418)⟩, ⟨24942,.quadratic (2855586314555333)⟩, ⟨24943,.quadratic (2855514685392097)⟩, ⟨24944,.quadratic (2855471484583927)⟩, ⟨30345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21352,.truncation 3⟩, ⟨27552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17757,.truncation 4⟩, ⟨23576,.truncation 2⟩, ⟨24759,.neighbor⟩, ⟨24944,.truncation 2⟩, ⟨31145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20210,.truncation 3⟩, ⟨21352,.neighbor⟩, ⟨27165,.truncation 1⟩, ⟨27552,.neighbor⟩, ⟨28352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17757,.truncation 4⟩, ⟨23576,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20209,.truncation 3⟩, ⟨21352,.neighbor⟩, ⟨27165,.truncation 1⟩, ⟨28352,.neighbor⟩, ⟨28535,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17757,.truncation 4⟩, ⟨23576,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32745,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20130,.truncation 3⟩, ⟨21352,.neighbor⟩, ⟨27165,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1410

private def plans : List Plan := [⟨Stage1409.overrides,Stage1409.pieces⟩, ⟨Stage1410.overrides,Stage1410.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1410 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3589 (ordinaryHeadBands% 3589,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1408 Rebate800OrdinaryScanReads1406To1408.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1408<headSlot k) (high : headSlot k≤1410) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1409 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1410 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1409=3589 by decide +kernel] at lower
  rw [show firstHeadScore 1410=3593 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3589≤k := lower.trans starts
  have beforeEnd : k<3601 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1408 1410
    Rebate800OrdinaryScanReads1406To1408.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1408To1410

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1410To1412

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1411

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17740,.truncation 4⟩, ⟨24747,.truncation 2⟩, ⟨24748,.quadratic (2866831096350901)⟩, ⟨24749,.quadratic (2866750038936364)⟩, ⟨24750,.quadratic (2866671212031369)⟩, ⟨24751,.quadratic (2866590284351966)⟩, ⟨24752,.quadratic (2866549394368134)⟩, ⟨24753,.quadratic (2866468664534225)⟩, ⟨24754,.quadratic (2866390601347227)⟩, ⟨24755,.quadratic (2866310002100992)⟩, ⟨24756,.quadratic (2866270400588002)⟩, ⟨24757,.quadratic (2866189999753518)⟩, ⟨24758,.quadratic (2866113010431169)⟩, ⟨24759,.quadratic (2866032581399125)⟩, ⟨24760,.quadratic (2866062363434723)⟩, ⟨24761,.quadratic (2865981883798121)⟩, ⟨24762,.quadratic (2865904945738548)⟩, ⟨24763,.quadratic (2865824597582280)⟩, ⟨24764,.quadratic (2865784056366586)⟩, ⟨24765,.quadratic (2865703906382876)⟩, ⟨24766,.quadratic (2865628604111913)⟩, ⟨24767,.quadratic (2865548586548154)⟩, ⟨24768,.quadratic (2865508423136830)⟩, ⟨24769,.quadratic (2865428603679400)⟩, ⟨24770,.quadratic (2865353513526148)⟩, ⟨24771,.quadratic (2865273667412722)⟩, ⟨24772,.quadratic (2865303044382022)⟩, ⟨24773,.quadratic (2865223147085446)⟩, ⟨24774,.quadratic (2865148983799349)⟩, ⟨24775,.quadratic (2865069220402746)⟩, ⟨24776,.quadratic (2865028112782671)⟩, ⟨24777,.quadratic (2864948546711616)⟩, ⟨24778,.quadratic (2864875157820666)⟩, ⟨24779,.quadratic (2864795726954015)⟩, ⟨24780,.quadratic (2864755918719570)⟩, ⟨24781,.quadratic (2864676685671267)⟩, ⟨24782,.quadratic (2864604390271785)⟩, ⟨24783,.quadratic (2864525133191882)⟩, ⟨24784,.quadratic (2864553184046591)⟩, ⟨24785,.quadratic (2864473874064990)⟩, ⟨24786,.quadratic (2864401635297468)⟩, ⟨24787,.quadratic (2864322461700131)⟩, ⟨24788,.quadratic (2864281707015162)⟩, ⟨24789,.quadratic (2864202730731766)⟩, ⟨24790,.quadratic (2864132148940132)⟩, ⟨24791,.quadratic (2864053310499016)⟩, ⟨24792,.quadratic (2864012936344510)⟩, ⟨24793,.quadratic (2863934295024442)⟩, ⟨24794,.quadratic (2863863931048666)⟩, ⟨24795,.quadratic (2863785267746278)⟩, ⟨24796,.quadratic (2863812909258968)⟩, ⟨24797,.quadratic (2863734192207112)⟩, ⟨24798,.quadratic (2863664769218295)⟩, ⟨24799,.quadratic (2863586191232294)⟩, ⟨24800,.quadratic (2863544866615754)⟩, ⟨24801,.quadratic (2863466485332306)⟩, ⟨24802,.quadratic (2863397851567253)⟩, ⟨24803,.quadratic (2863319610068501)⟩, ⟨24804,.quadratic (2863279595545357)⟩, ⟨24805,.quadratic (2863201551249763)⟩, ⟨24806,.quadratic (2863134022226613)⟩, ⟨24807,.quadratic (2863055956908727)⟩, ⟨24808,.quadratic (2863082256900167)⟩, ⟨24809,.quadratic (2863004136756202)⟩, ⟨24810,.quadratic (2862936669409715)⟩, ⟨24811,.quadratic (2862858690664208)⟩, ⟨24812,.quadratic (2862817722808853)⟩, ⟨24813,.quadratic (2862739940599440)⟩, ⟨24814,.quadratic (2862674149835249)⟩, ⟨24815,.quadratic (2862596510226041)⟩, ⟨24816,.quadratic (2862555925314257)⟩, ⟨24817,.quadratic (2862478481969004)⟩, ⟨24818,.quadratic (2862412925448632)⟩, ⟨24819,.quadratic (2862335462601434)⟩, ⟨24820,.quadratic (2862361350446031)⟩, ⟨24821,.quadratic (2862283831580110)⟩, ⟨24822,.quadratic (2862219220480176)⟩, ⟨24823,.quadratic (2862141845877033)⟩, ⟨24824,.quadratic (2862100302946771)⟩, ⟨24825,.quadratic (2862023123787981)⟩, ⟨24826,.quadratic (2861959311484522)⟩, ⟨24827,.quadratic (2861882277797422)⟩, ⟨24828,.quadratic (2861842056271202)⟩, ⟨24829,.quadratic (2861765218320474)⟩, ⟨24830,.quadratic (2861702532243757)⟩, ⟨24831,.quadratic (2861625678653601)⟩, ⟨24832,.quadratic (2861650216039567)⟩, ⟨24833,.quadratic (2861573304209943)⟩, ⟨24834,.quadratic (2861510681417627)⟩, ⟨24835,.quadratic (2861433917051428)⟩, ⟨24836,.quadratic (2861392736851993)⟩, ⟨24837,.quadratic (2861316166900540)⟩, ⟨24838,.quadratic (2861255239825058)⟩, ⟨24839,.quadratic (2861178818921022)⟩, ⟨24840,.quadratic (2861138023966628)⟩, ⟨24841,.quadratic (2861061797043304)⟩, ⟨24842,.quadratic (2861001111299308)⟩, ⟨24843,.quadratic (2860924870806806)⟩, ⟨24844,.quadratic (2860948992938931)⟩, ⟨24845,.quadratic (2860872692097442)⟩, ⟨24846,.quadratic (2860812961086632)⟩, ⟨24847,.quadratic (2860736811032649)⟩, ⟨24848,.quadratic (2860695051294512)⟩, ⟨24849,.quadratic (2860619094021464)⟩, ⟨24850,.quadratic (2860560173246803)⟩, ⟨24851,.quadratic (2860484367662117)⟩, ⟨24852,.quadratic (2860443939956869)⟩, ⟨24853,.quadratic (2860368327240060)⟩, ⟨24854,.quadratic (2860310549230960)⟩, ⟨24855,.quadratic (2860234925657766)⟩, ⟨24856,.quadratic (2860257681743858)⟩, ⟨24857,.quadratic (2860181995370142)⟩, ⟨24858,.quadratic (2860124285915063)⟩, ⟨24859,.quadratic (2860048753449036)⟩, ⟨24860,.quadratic (2860007357935273)⟩, ⟨24861,.quadratic (2859932016837216)⟩, ⟨24862,.quadratic (2859876022752413)⟩, ⟨24863,.quadratic (2859800837239270)⟩, ⟨24864,.quadratic (2859759829056571)⟩, ⟨24865,.quadratic (2859684834872714)⟩, ⟨24866,.quadratic (2859629090501263)⟩, ⟨24867,.quadratic (2859554087608270)⟩, ⟨24868,.quadratic (2859576420733604)⟩, ⟨24869,.quadratic (2859501352980184)⟩, ⟨24870,.quadratic (2859446579756898)⟩, ⟨24871,.quadratic (2859371669464207)⟩, ⟨24872,.quadratic (2859329688566431)⟩, ⟨24873,.quadratic (2859254968371976)⟩, ⟨24874,.quadratic (2859201016604010)⟩, ⟨24875,.quadratic (2859126454659080)⟩, ⟨24876,.quadratic (2859085817004823)⟩, ⟨24877,.quadratic (2859011445383429)⟩, ⟨24878,.quadratic (2858958653195307)⟩, ⟨24879,.quadratic (2858884275697559)⟩, ⟨24880,.quadratic (2858905229600301)⟩, ⟨24881,.quadratic (2858830785578307)⟩, ⟨24882,.quadratic (2858778063335981)⟩, ⟨24883,.quadratic (2858703779174533)⟩, ⟨24884,.quadratic (2858662166071061)⟩, ⟨24885,.quadratic (2858588071870299)⟩, ⟨24886,.quadratic (2858537084423653)⟩, ⟨24887,.quadratic (2858463151062358)⟩, ⟨24888,.quadratic (2858421927766184)⟩, ⟨24889,.quadratic (2858348184324928)⟩, ⟨24890,.quadratic (2858297458194737)⟩, ⟨24891,.quadratic (2858223709963315)⟩, ⟨24892,.quadratic (2858244236119771)⟩, ⟨24893,.quadratic (2858170420822722)⟩, ⟨24894,.quadratic (2858120673583552)⟩, ⟨24895,.quadratic (2858047019866784)⟩, ⟨24896,.quadratic (2858004815199386)⟩, ⟨24897,.quadratic (2857931351178745)⟩, ⟨24898,.quadratic (2857882435007758)⟩, ⟨24899,.quadratic (2857809132945894)⟩, ⟨24900,.quadratic (2857768281994495)⟩, ⟨24901,.quadratic (2857695170361163)⟩, ⟨24902,.quadratic (2857647432518781)⟩, ⟨24903,.quadratic (2857574316933276)⟩, ⟨24904,.quadratic (2857593450069414)⟩, ⟨24905,.quadratic (2857520266537091)⟩, ⟨24906,.quadratic (2857472601327811)⟩, ⟨24907,.quadratic (2857399580290879)⟩, ⟨24908,.quadratic (2857357744642021)⟩, ⟨24909,.quadratic (2857284913744700)⟩, ⟨24910,.quadratic (2857239003426521)⟩, ⟨24911,.quadratic (2857166336314592)⟩, ⟨24912,.quadratic (2857124891821983)⟩, ⟨24913,.quadratic (2857052415100721)⟩, ⟨24914,.quadratic (2857006770401748)⟩, ⟨24915,.quadratic (2856934291137038)⟩, ⟨24916,.quadratic (2856952989315405)⟩, ⟨24917,.quadratic (2856880442368337)⟩, ⟨24918,.quadratic (2856835793407578)⟩, ⟨24919,.quadratic (2856763410671142)⟩, ⟨24920,.quadratic (2856720977336089)⟩, ⟨24921,.quadratic (2856648784985851)⟩, ⟨24922,.quadratic (2856604981260847)⟩, ⟨24923,.quadratic (2856532953866972)⟩, ⟨24924,.quadratic (2856491885641348)⟩, ⟨24925,.quadratic (2856420049179233)⟩, ⟨24926,.quadratic (2856377437758357)⟩, ⟨24927,.quadratic (2856305599149973)⟩, ⟨24928,.quadratic (2856322888364212)⟩, ⟨24929,.quadratic (2856250980732627)⟩, ⟨24930,.quadratic (2856208448540205)⟩, ⟨24931,.quadratic (2856136707937426)⟩, ⟨24932,.quadratic (2856094647515082)⟩, ⟨24933,.quadratic (2856023096785950)⟩, ⟨30341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21338,.truncation 3⟩, ⟨27544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17739,.truncation 4⟩, ⟨23564,.truncation 2⟩, ⟨24747,.neighbor⟩, ⟨24934,.truncation 2⟩, ⟨31141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20195,.truncation 3⟩, ⟨20199,.neighbor⟩, ⟨20200,.truncation 3⟩, ⟨21338,.neighbor⟩, ⟨27157,.truncation 1⟩, ⟨27544,.neighbor⟩, ⟨28344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17739,.truncation 4⟩, ⟨23564,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20193,.truncation 3⟩, ⟨21338,.neighbor⟩, ⟨27157,.truncation 1⟩, ⟨28344,.neighbor⟩, ⟨28529,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17739,.truncation 4⟩, ⟨23564,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32741,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20114,.truncation 3⟩, ⟨21338,.neighbor⟩, ⟨27157,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1411

namespace Stage1412

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17723,.truncation 4⟩, ⟨24735,.truncation 2⟩, ⟨24736,.quadratic (2867468502427611)⟩, ⟨24737,.quadratic (2867387368570282)⟩, ⟨24738,.quadratic (2867307162623375)⟩, ⟨24739,.quadratic (2867226156621498)⟩, ⟨24740,.quadratic (2867186326315622)⟩, ⟨24741,.quadratic (2867105518836270)⟩, ⟨24742,.quadratic (2867026073099631)⟩, ⟨24743,.quadratic (2866945394439011)⟩, ⟨24744,.quadratic (2866906848948517)⟩, ⟨24745,.quadratic (2866826241097559)⟩, ⟨24746,.quadratic (2866747830344279)⟩, ⟨24747,.quadratic (2866667321519833)⟩, ⟨24748,.quadratic (2866698917576941)⟩, ⟨24749,.quadratic (2866618359181902)⟩, ⟨24750,.quadratic (2866540031580152)⟩, ⟨24751,.quadratic (2866459603279411)⟩, ⟨24752,.quadratic (2866420124642508)⟩, ⟨24753,.quadratic (2866339894858999)⟩, ⟨24754,.quadratic (2866263197287172)⟩, ⟨24755,.quadratic (2866183098515340)⟩, ⟨24756,.quadratic (2866143997729302)⟩, ⟨24757,.quadratic (2866064097517637)⟩, ⟨24758,.quadratic (2865987609095431)⟩, ⟨24759,.quadratic (2865907680890450)⟩, ⟨24760,.quadratic (2865938878589922)⟩, ⟨24761,.quadratic (2865858900317839)⟩, ⟨24762,.quadratic (2865783329931360)⟩, ⟨24763,.quadratic (2865703483861750)⟩, ⟨24764,.quadratic (2865663445020152)⟩, ⟨24765,.quadratic (2865583797181679)⟩, ⟨24766,.quadratic (2865508997557994)⟩, ⟨24767,.quadratic (2865429482642281)⟩, ⟨24768,.quadratic (2865390739485562)⟩, ⟨24769,.quadratic (2865311423123143)⟩, ⟨24770,.quadratic (2865237709116863)⟩, ⟨24771,.quadratic (2865158367114940)⟩, ⟨24772,.quadratic (2865188248231784)⟩, ⟨24773,.quadratic (2865108854959438)⟩, ⟨24774,.quadratic (2865035196234383)⟩, ⟨24775,.quadratic (2864955937521678)⟩, ⟨24776,.quadratic (2864916254625347)⟩, ⟨24777,.quadratic (2864837193707073)⟩, ⟨24778,.quadratic (2864765187147346)⟩, ⟨24779,.quadratic (2864686262280122)⟩, ⟨24780,.quadratic (2864646959835422)⟩, ⟨24781,.quadratic (2864568232908697)⟩, ⟨24782,.quadratic (2864496444026953)⟩, ⟨24783,.quadratic (2864417693411225)⟩, ⟨24784,.quadratic (2864447173434934)⟩, ⟨24785,.quadratic (2864368370513440)⟩, ⟨24786,.quadratic (2864297513190759)⟩, ⟨24787,.quadratic (2864218847388746)⟩, ⟨24788,.quadratic (2864178600490712)⟩, ⟨24789,.quadratic (2864100132231127)⟩, ⟨24790,.quadratic (2864030059057504)⟩, ⟨24791,.quadratic (2863951728887503)⟩, ⟨24792,.quadratic (2863912788424161)⟩, ⟨24793,.quadratic (2863834655960132)⟩, ⟨24794,.quadratic (2863765679344663)⟩, ⟨24795,.quadratic (2863687525445342)⟩, ⟨24796,.quadratic (2863715676121562)⟩, ⟨24797,.quadratic (2863637468660566)⟩, ⟨24798,.quadratic (2863568556013721)⟩, ⟨24799,.quadratic (2863490488012257)⟩, ⟨24800,.quadratic (2863450601452377)⟩, ⟨24801,.quadratic (2863372730795386)⟩, ⟨24802,.quadratic (2863305487822583)⟩, ⟨24803,.quadratic (2863227757734098)⟩, ⟨24804,.quadratic (2863188254135023)⟩, ⟨24805,.quadratic (2863110721395595)⟩, ⟨24806,.quadratic (2863043704551573)⟩, ⟨24807,.quadratic (2862966151126712)⟩, ⟨24808,.quadratic (2862993893847690)⟩, ⟨24809,.quadratic (2862916286089300)⟩, ⟨24810,.quadratic (2862850215269399)⟩, ⟨24811,.quadratic (2862772749466131)⟩, ⟨24812,.quadratic (2862732294213204)⟩, ⟨24813,.quadratic (2862655025216583)⟩, ⟨24814,.quadratic (2862589747915297)⟩, ⟨24815,.quadratic (2862512621843813)⟩, ⟨24816,.quadratic (2862473484429797)⟩, ⟨24817,.quadratic (2862396555302936)⟩, ⟨24818,.quadratic (2862332400056618)⟩, ⟨24819,.quadratic (2862255452168962)⟩, ⟨24820,.quadratic (2862281854581639)⟩, ⟨24821,.quadratic (2862204850743653)⟩, ⟨24822,.quadratic (2862140755340310)⟩, ⟨24823,.quadratic (2862063896301979)⟩, ⟨24824,.quadratic (2862023805784203)⟩, ⟨24825,.quadratic (2861947142726645)⟩, ⟨24826,.quadratic (2861884735096197)⟩, ⟨24827,.quadratic (2861808218479434)⟩, ⟨24828,.quadratic (2861768513401044)⟩, ⟨24829,.quadratic (2861692192302126)⟩, ⟨24830,.quadratic (2861630023495684)⟩, ⟨24831,.quadratic (2861553687143999)⟩, ⟨24832,.quadratic (2861579681253211)⟩, ⟨24833,.quadratic (2861503286910590)⟩, ⟨24834,.quadratic (2861442073035134)⟩, ⟨24835,.quadratic (2861365826872747)⟩, ⟨24836,.quadratic (2861325164269599)⟩, ⟨24837,.quadratic (2861249112443542)⟩, ⟨24838,.quadratic (2861188703776412)⟩, ⟨24839,.quadratic (2861112801164320)⟩, ⟨24840,.quadratic (2861073466875691)⟩, ⟨24841,.quadratic (2860997758672670)⟩, ⟨24842,.quadratic (2860938480676006)⟩, ⟨24843,.quadratic (2860862759378566)⟩, ⟨24844,.quadratic (2860887399904256)⟩, ⟨24845,.quadratic (2860811618034614)⟩, ⟨24846,.quadratic (2860752406289696)⟩, ⟨24847,.quadratic (2860676775553723)⟩, ⟨24848,.quadratic (2860636480456296)⟩, ⟨24849,.quadratic (2860561042710983)⟩, ⟨24850,.quadratic (2860503539745304)⟩, ⟨24851,.quadratic (2860428254633436)⟩, ⟨24852,.quadratic (2860388346685878)⟩, ⟨24853,.quadratic (2860313254084511)⟩, ⟨24854,.quadratic (2860255996541932)⟩, ⟨24855,.quadratic (2860180893993609)⟩, ⟨24856,.quadratic (2860205119270662)⟩, ⟨24857,.quadratic (2860129954047699)⟩, ⟨24858,.quadratic (2860073664647134)⟩, ⟨24859,.quadratic (2859998654534880)⟩, ⟨24860,.quadratic (2859957780665964)⟩, ⟨24861,.quadratic (2859882961567237)⟩, ⟨24862,.quadratic (2859827489853543)⟩, ⟨24863,.quadratic (2859752827109916)⟩, ⟨24864,.quadratic (2859713292713608)⟩, ⟨24865,.quadratic (2859638821373978)⟩, ⟨24866,.quadratic (2859584500959037)⟩, ⟨24867,.quadratic (2859510021975187)⟩, ⟨24868,.quadratic (2859532878514087)⟩, ⟨24869,.quadratic (2859458334497249)⟩, ⟨24870,.quadratic (2859404085110115)⟩, ⟨24871,.quadratic (2859329699006217)⟩, ⟨24872,.quadratic (2859289196660285)⟩, ⟨24873,.quadratic (2859215001105225)⟩, ⟨24874,.quadratic (2859162476791787)⟩, ⟨24875,.quadratic (2859088440268983)⟩, ⟨24876,.quadratic (2859048327615780)⟩, ⟨24877,.quadratic (2858974481615571)⟩, ⟨24878,.quadratic (2858922215086161)⟩, ⟨24879,.quadratic (2858848363279846)⟩, ⟨24880,.quadratic (2858870800079064)⟩, ⟨24881,.quadratic (2858796882458661)⟩, ⟨24882,.quadratic (2858745592885381)⟩, ⟨24883,.quadratic (2858671835337576)⟩, ⟨24884,.quadratic (2858630748302352)⟩, ⟨24885,.quadratic (2858557180870447)⟩, ⟨24886,.quadratic (2858506720234851)⟩, ⟨24887,.quadratic (2858433313403950)⟩, ⟨24888,.quadratic (2858393576682111)⟩, ⟨24889,.quadratic (2858320360654630)⟩, ⟨24890,.quadratic (2858271068216829)⟩, ⟨24891,.quadratic (2858197847345705)⟩, ⟨24892,.quadratic (2858218900640034)⟩, ⟨24893,.quadratic (2858145613088609)⟩, ⟨24894,.quadratic (2858096393594156)⟩, ⟨24895,.quadratic (2858023267389506)⟩, ⟨24896,.quadratic (2857982553338769)⟩, ⟨24897,.quadratic (2857909617523961)⟩, ⟨24898,.quadratic (2857862140838503)⟩, ⟨24899,.quadratic (2857789367198221)⟩, ⟨24900,.quadratic (2857749044270840)⟩, ⟨24901,.quadratic (2857676461212961)⟩, ⟨24902,.quadratic (2857629252236473)⟩, ⟨24903,.quadratic (2857556665175590)⟩, ⟨24904,.quadratic (2857577293247004)⟩, ⟨24905,.quadratic (2857504639176967)⟩, ⟨24906,.quadratic (2857458417941760)⟩, ⟨24907,.quadratic (2857385926639895)⟩, ⟨24908,.quadratic (2857344620680752)⟩, ⟨24909,.quadratic (2857272320162118)⟩, ⟨24910,.quadratic (2857226940281712)⟩, ⟨24911,.quadratic (2857154803408847)⟩, ⟨24912,.quadratic (2857114858789865)⟩, ⟨24913,.quadratic (2857042913446070)⟩, ⟨24914,.quadratic (2856998714039087)⟩, ⟨24915,.quadratic (2856926766326741)⟩, ⟨24916,.quadratic (2856945996013221)⟩, ⟨24917,.quadratic (2856873980874899)⟩, ⟨24918,.quadratic (2856829863727749)⟩, ⟨24919,.quadratic (2856758013176787)⟩, ⟨24920,.quadratic (2856717084788593)⟩, ⟨24921,.quadratic (2856645425057245)⟩, ⟨24922,.quadratic (2856603072753458)⟩, ⟨24923,.quadratic (2856531578921896)⟩, ⟨24924,.quadratic (2856491044475534)⟩, ⟨24925,.quadratic (2856419741806612)⟩, ⟨30337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21326,.truncation 3⟩, ⟨27536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17723,.truncation 4⟩, ⟨23552,.truncation 2⟩, ⟨24735,.neighbor⟩, ⟨24926,.truncation 2⟩, ⟨31137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20181,.truncation 3⟩, ⟨20182,.neighbor⟩, ⟨20183,.truncation 3⟩, ⟨20184,.neighbor⟩, ⟨20188,.truncation 3⟩, ⟨20189,.neighbor⟩, ⟨20192,.truncation 3⟩, ⟨21326,.neighbor⟩, ⟨27149,.truncation 1⟩, ⟨27536,.neighbor⟩, ⟨28336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17722,.truncation 4⟩, ⟨23552,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20177,.truncation 3⟩, ⟨21326,.neighbor⟩, ⟨27149,.truncation 1⟩, ⟨28336,.neighbor⟩, ⟨28523,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17721,.truncation 4⟩, ⟨23552,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20098,.truncation 3⟩, ⟨21326,.neighbor⟩, ⟨27149,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1412

private def plans : List Plan := [⟨Stage1411.overrides,Stage1411.pieces⟩, ⟨Stage1412.overrides,Stage1412.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1412 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3597 (ordinaryHeadBands% 3597,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1410 Rebate800OrdinaryScanReads1408To1410.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1410<headSlot k) (high : headSlot k≤1412) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1411 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1412 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1411=3597 by decide +kernel] at lower
  rw [show firstHeadScore 1412=3601 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3597≤k := lower.trans starts
  have beforeEnd : k<3609 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1410 1412
    Rebate800OrdinaryScanReads1408To1410.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1410To1412

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1412To1414

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1413

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17705,.truncation 4⟩, ⟨24723,.truncation 2⟩, ⟨24724,.quadratic (2868104642171687)⟩, ⟨24725,.quadratic (2868023431956308)⟩, ⟨24726,.quadratic (2867942285257848)⟩, ⟨24727,.quadratic (2867861201624037)⟩, ⟨24728,.quadratic (2867822423439713)⟩, ⟨24729,.quadratic (2867741538760737)⟩, ⟨24730,.quadratic (2867660718757019)⟩, ⟨24731,.quadratic (2867579961118663)⟩, ⟨24732,.quadratic (2867542463828781)⟩, ⟨24733,.quadratic (2867461776115906)⟩, ⟨24734,.quadratic (2867381987201688)⟩, ⟨24735,.quadratic (2867301398982730)⟩, ⟨24736,.quadratic (2867334797725844)⟩, ⟨24737,.quadratic (2867254161278443)⟩, ⟨24738,.quadratic (2867174453051673)⟩, ⟨24739,.quadratic (2867093945079033)⟩, ⟨24740,.quadratic (2867055520852656)⟩, ⟨24741,.quadratic (2866975211845114)⟩, ⟨24742,.quadratic (2866897127051512)⟩, ⟨24743,.quadratic (2866816947583476)⟩, ⟨24744,.quadratic (2866778901534440)⟩, ⟨24745,.quadratic (2866698793051213)⟩, ⟨24746,.quadratic (2866620881821134)⟩, ⟨24747,.quadratic (2866540872468074)⟩, ⟨24748,.quadratic (2866573879015355)⟩, ⟨24749,.quadratic (2866493820716617)⟩, ⟨24750,.quadratic (2866416857933957)⟩, ⟨24751,.quadratic (2866336930322376)⟩, ⟨24752,.quadratic (2866297952589083)⟩, ⟨24753,.quadratic (2866218223506030)⟩, ⟨24754,.quadratic (2866142027106150)⟩, ⟨24755,.quadratic (2866062429414894)⟩, ⟨24756,.quadratic (2866024743568332)⟩, ⟨24757,.quadratic (2865945345050453)⟩, ⟨24758,.quadratic (2865870223608308)⟩, ⟨24759,.quadratic (2865790797851247)⟩, ⟨24760,.quadratic (2865822498196308)⟩, ⟨24761,.quadratic (2865743022377206)⟩, ⟨24762,.quadratic (2865667954907325)⟩, ⟨24763,.quadratic (2865588611838261)⟩, ⟨24764,.quadratic (2865549992563859)⟩, ⟨24765,.quadratic (2865470848180950)⟩, ⟨24766,.quadratic (2865397424189730)⟩, ⟨24767,.quadratic (2865318413694676)⟩, ⟨24768,.quadratic (2865280174977441)⟩, ⟨24769,.quadratic (2865201363067689)⟩, ⟨24770,.quadratic (2865128154019663)⟩, ⟨24771,.quadratic (2865049316973311)⟩, ⟨24772,.quadratic (2865080621989428)⟩, ⟨24773,.quadratic (2865001734217100)⟩, ⟨24774,.quadratic (2864929457145626)⟩, ⟨24775,.quadratic (2864850704746260)⟩, ⟨24776,.quadratic (2864811527970632)⟩, ⟨24777,.quadratic (2864732973472960)⟩, ⟨24778,.quadratic (2864661473766026)⟩, ⟨24779,.quadratic (2864583055727979)⟩, ⟨24780,.quadratic (2864545181795079)⟩, ⟨24781,.quadratic (2864466962288166)⟩, ⟨24782,.quadratic (2864396554394184)⟩, ⟨24783,.quadratic (2864318311803614)⟩, ⟨24784,.quadratic (2864348299688320)⟩, ⟨24785,.quadratic (2864270004985839)⟩, ⟨24786,.quadratic (2864199656588219)⟩, ⟨24787,.quadratic (2864121499188012)⟩, ⟨24788,.quadratic (2864082685033266)⟩, ⟨24789,.quadratic (2864004725801469)⟩, ⟨24790,.quadratic (2863936039231387)⟩, ⟨24791,.quadratic (2863858218786554)⟩, ⟨24792,.quadratic (2863819787793874)⟩, ⟨24793,.quadratic (2863742165291341)⟩, ⟨24794,.quadratic (2863673699432176)⟩, ⟨24795,.quadratic (2863596055961094)⟩, ⟨24796,.quadratic (2863625643944444)⟩, ⟨24797,.quadratic (2863547947423981)⟩, ⟨24798,.quadratic (2863480424826308)⟩, ⟨24799,.quadratic (2863402868430086)⟩, ⟨24800,.quadratic (2863363493007030)⟩, ⟨24801,.quadratic (2863286134093724)⟩, ⟨24802,.quadratic (2863219403308638)⟩, ⟨24803,.quadratic (2863142185180829)⟩, ⟨24804,.quadratic (2863104123462013)⟩, ⟨24805,.quadratic (2863027103399395)⟩, ⟨24806,.quadratic (2862961482331356)⟩, ⟨24807,.quadratic (2862884442165354)⟩, ⟨24808,.quadratic (2862912697888853)⟩, ⟨24809,.quadratic (2862835603732368)⟩, ⟨24810,.quadratic (2862770046776164)⟩, ⟨24811,.quadratic (2862693094938472)⟩, ⟨24812,.quadratic (2862654086530246)⟩, ⟨24813,.quadratic (2862577332031180)⟩, ⟨24814,.quadratic (2862513455548353)⟩, ⟨24815,.quadratic (2862436844874706)⟩, ⟨24816,.quadratic (2862398222415746)⟩, ⟨24817,.quadratic (2862321808752596)⟩, ⟨24818,.quadratic (2862258169655071)⟩, ⟨24819,.quadratic (2862181737640002)⟩, ⟨24820,.quadratic (2862209591599967)⟩, ⟨24821,.quadratic (2862133104055210)⟩, ⟨24822,.quadratic (2862070412235565)⟩, ⟨24823,.quadratic (2861994070237650)⟩, ⟨24824,.quadratic (2861954496133094)⟩, ⟨24825,.quadratic (2861878349814591)⟩, ⟨24826,.quadratic (2861816459361903)⟩, ⟨24827,.quadratic (2861740459920557)⟩, ⟨24828,.quadratic (2861702210527530)⟩, ⟨24829,.quadratic (2861626406944278)⟩, ⟨24830,.quadratic (2861565646173197)⟩, ⟨24831,.quadratic (2861489827987167)⟩, ⟨24832,.quadratic (2861516339522332)⟩, ⟨24833,.quadratic (2861440463241627)⟩, ⟨24834,.quadratic (2861379767671632)⟩, ⟨24835,.quadratic (2861304039665541)⟩, ⟨24836,.quadratic (2861264836464635)⟩, ⟨24837,.quadratic (2861189303108417)⟩, ⟨24838,.quadratic (2861130300964932)⟩, ⟨24839,.quadratic (2861054917414436)⟩, ⟨24840,.quadratic (2861016101475345)⟩, ⟨24841,.quadratic (2860940912026159)⟩, ⟨24842,.quadratic (2860882153159958)⟩, ⟨24843,.quadratic (2860806951302757)⟩, ⟨24844,.quadratic (2860833055490449)⟩, ⟨24845,.quadratic (2860757793082117)⟩, ⟨24846,.quadratic (2860699998266684)⟩, ⟨24847,.quadratic (2860624888338442)⟩, ⟨24848,.quadratic (2860585113319992)⟩, ⟨24849,.quadratic (2860510195999740)⟩, ⟨24850,.quadratic (2860453213847215)⟩, ⟨24851,.quadratic (2860378450050448)⟩, ⟨24852,.quadratic (2860340010412190)⟩, ⟨24853,.quadratic (2860265439187196)⟩, ⟨24854,.quadratic (2860209600970700)⟩, ⟨24855,.quadratic (2860135021038520)⟩, ⟨24856,.quadratic (2860159768188325)⟩, ⟨24857,.quadratic (2860085125131757)⟩, ⟨24858,.quadratic (2860029358167866)⟩, ⟨24859,.quadratic (2859954870994154)⟩, ⟨24860,.quadratic (2859915470194509)⟩, ⟨24861,.quadratic (2859841174237402)⟩, ⟨24862,.quadratic (2859787125671873)⟩, ⟨24863,.quadratic (2859712986995694)⟩, ⟨24864,.quadratic (2859673976095967)⟩, ⟨24865,.quadratic (2859600028699215)⟩, ⟨24866,.quadratic (2859546232383924)⟩, ⟨24867,.quadratic (2859472277728126)⟩, ⟨24868,.quadratic (2859496611982006)⟩, ⟨24869,.quadratic (2859422592950149)⟩, ⟨24870,.quadratic (2859369770326624)⟩, ⟨24871,.quadratic (2859295909625837)⟩, ⟨24872,.quadratic (2859255932342550)⟩, ⟨24873,.quadratic (2859182262477236)⟩, ⟨24874,.quadratic (2859130263783877)⟩, ⟨24875,.quadratic (2859056752728831)⟩, ⟨24876,.quadratic (2859018121552040)⟩, ⟨24877,.quadratic (2858944801702509)⟩, ⟨24878,.quadratic (2858893966602202)⟩, ⟨24879,.quadratic (2858820641147250)⟩, ⟨24880,.quadratic (2858843603814313)⟩, ⟨24881,.quadratic (2858770212888514)⟩, ⟨24882,.quadratic (2858719449933216)⟩, ⟨24883,.quadratic (2858646218728068)⟩, ⟨24884,.quadratic (2858606617076526)⟩, ⟨24885,.quadratic (2858533576912629)⟩, ⟨24886,.quadratic (2858484548796054)⟩, ⟨24887,.quadratic (2858411669282078)⟩, ⟨24888,.quadratic (2858372459497238)⟩, ⟨24889,.quadratic (2858299770907545)⟩, ⟨24890,.quadratic (2858251006109760)⟩, ⟨24891,.quadratic (2858178312603729)⟩, ⟨24892,.quadratic (2858200855312492)⟩, ⟨24893,.quadratic (2858128095799235)⟩, ⟨24894,.quadratic (2858080314805698)⟩, ⟨24895,.quadratic (2858007716922382)⟩, ⟨24896,.quadratic (2857967530970133)⟩, ⟨24897,.quadratic (2857895123913284)⟩, ⟨24898,.quadratic (2857848176377121)⟩, ⟨24899,.quadratic (2857775931478716)⟩, ⟨24900,.quadratic (2857737102630508)⟩, ⟨24901,.quadratic (2857665049335394)⟩, ⟨24902,.quadratic (2857619283428314)⟩, ⟨24903,.quadratic (2857547226299357)⟩, ⟨24904,.quadratic (2857568384404376)⟩, ⟨24905,.quadratic (2857496261014575)⟩, ⟨24906,.quadratic (2857450570346390)⟩, ⟨24907,.quadratic (2857378609524654)⟩, ⟨24908,.quadratic (2857338802675696)⟩, ⟨24909,.quadratic (2857267033534358)⟩, ⟨24910,.quadratic (2857223098000589)⟩, ⟨24911,.quadratic (2857151493063618)⟩, ⟨24912,.quadratic (2857112080347001)⟩, ⟨24913,.quadratic (2857040667009189)⟩, ⟨24914,.quadratic (2856996999633360)⟩, ⟨24915,.quadratic (2856925584373214)⟩, ⟨30333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21312,.truncation 3⟩, ⟨27528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17705,.truncation 4⟩, ⟨23540,.truncation 2⟩, ⟨24723,.neighbor⟩, ⟨24916,.truncation 2⟩, ⟨31133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20176,.truncation 3⟩, ⟨21312,.neighbor⟩, ⟨27141,.truncation 1⟩, ⟨27528,.neighbor⟩, ⟨28328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17705,.truncation 4⟩, ⟨23540,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20162,.truncation 3⟩, ⟨21312,.neighbor⟩, ⟨27141,.truncation 1⟩, ⟨28328,.neighbor⟩, ⟨28518,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17705,.truncation 4⟩, ⟨23540,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32733,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20082,.truncation 3⟩, ⟨21312,.neighbor⟩, ⟨27141,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1413

namespace Stage1414

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17687,.truncation 4⟩, ⟨24711,.truncation 2⟩, ⟨24712,.quadratic (2868739092731487)⟩, ⟨24713,.quadratic (2868657806329357)⟩, ⟨24714,.quadratic (2868576581549031)⟩, ⟨24715,.quadratic (2868495420882927)⟩, ⟨24716,.quadratic (2868456403157249)⟩, ⟨24717,.quadratic (2868375441371318)⟩, ⟨24718,.quadratic (2868294542178532)⟩, ⟨24719,.quadratic (2868213706451908)⟩, ⟨24720,.quadratic (2868176821258731)⟩, ⟨24721,.quadratic (2868096054387478)⟩, ⟨24722,.quadratic (2868015324443249)⟩, ⟨24723,.quadratic (2867934657469503)⟩, ⟨24724,.quadratic (2867969418412060)⟩, ⟨24725,.quadratic (2867888704099782)⟩, ⟨24726,.quadratic (2867808053570635)⟩, ⟨24727,.quadratic (2867727466366051)⟩, ⟨24728,.quadratic (2867690089075893)⟩, ⟨24729,.quadratic (2867609701254814)⟩, ⟨24730,.quadratic (2867530238594014)⟩, ⟨24731,.quadratic (2867449978766529)⟩, ⟨24732,.quadratic (2867412979440442)⟩, ⟨24733,.quadratic (2867332789599768)⟩, ⟨24734,.quadratic (2867253498774622)⟩, ⟨24735,.quadratic (2867173408787938)⟩, ⟨24736,.quadratic (2867208212876147)⟩, ⟨24737,.quadratic (2867128075247916)⟩, ⟨24738,.quadratic (2867049727227170)⟩, ⟨24739,.quadratic (2866969718539241)⟩, ⟨24740,.quadratic (2866931793909234)⟩, ⟨24741,.quadratic (2866851984315289)⟩, ⟨24742,.quadratic (2866774399209646)⟩, ⟨24743,.quadratic (2866694719427819)⟩, ⟨24744,.quadratic (2866658083035478)⟩, ⟨24745,.quadratic (2866578474726054)⟩, ⟨24746,.quadratic (2866501927627366)⟩, ⟨24747,.quadratic (2866422419215938)⟩, ⟨24748,.quadratic (2866455926957032)⟩, ⟨24749,.quadratic (2866376369687477)⟩, ⟨24750,.quadratic (2866299908344741)⟩, ⟨24751,.quadratic (2866220482174759)⟩, ⟨24752,.quadratic (2866182918638909)⟩, ⟨24753,.quadratic (2866103691556527)⟩, ⟨24754,.quadratic (2866028861446054)⟩, ⟨24755,.quadratic (2865949766553993)⟩, ⟨24756,.quadratic (2865912583683305)⟩, ⟨24757,.quadratic (2865833687978323)⟩, ⟨24758,.quadratic (2865759069906438)⟩, ⟨24759,.quadratic (2865680147459020)⟩, ⟨24760,.quadratic (2865713266646452)⟩, ⟨24761,.quadratic (2865634294710395)⟩, ⟨24762,.quadratic (2865560602302358)⟩, ⟨24763,.quadratic (2865481763924666)⟩, ⟨24764,.quadratic (2865443649286184)⟩, ⟨24765,.quadratic (2865365009702538)⟩, ⟨24766,.quadratic (2865292090964980)⟩, ⟨24767,.quadratic (2865213585739289)⟩, ⟨24768,.quadratic (2865176770232571)⟩, ⟨24769,.quadratic (2865098464121260)⟩, ⟨24770,.quadratic (2865026636089760)⟩, ⟨24771,.quadratic (2864948305720479)⟩, ⟨24772,.quadratic (2864980117223670)⟩, ⟨24773,.quadratic (2864901736230969)⟩, ⟨24774,.quadratic (2864829966524755)⟩, ⟨24775,.quadratic (2864751721184275)⟩, ⟨24776,.quadratic (2864713971972273)⟩, ⟨24777,.quadratic (2864635925089127)⟩, ⟨24778,.quadratic (2864565805707854)⟩, ⟨24779,.quadratic (2864487895825010)⟩, ⟨24780,.quadratic (2864450529832644)⟩, ⟨24781,.quadratic (2864372818716257)⟩, ⟨24782,.quadratic (2864302919965024)⟩, ⟨24783,.quadratic (2864225186098227)⟩, ⟨24784,.quadratic (2864256606007600)⟩, ⟨24785,.quadratic (2864178820702769)⟩, ⟨24786,.quadratic (2864109858349515)⟩, ⟨24787,.quadratic (2864032211116848)⟩, ⟨24788,.quadratic (2863993906713127)⟩, ⟨24789,.quadratic (2863916457756252)⟩, ⟨24790,.quadratic (2863848282175402)⟩, ⟨24791,.quadratic (2863770972353700)⟩, ⟨24792,.quadratic (2863733977852199)⟩, ⟨24793,.quadratic (2863656866477341)⟩, ⟨24794,.quadratic (2863589789701472)⟩, ⟨24795,.quadratic (2863512657902843)⟩, ⟨24796,.quadratic (2863542757207215)⟩, ⟨24797,.quadratic (2863465572721170)⟩, ⟨24798,.quadratic (2863398562541644)⟩, ⟨24799,.quadratic (2863321518422582)⟩, ⟨24800,.quadratic (2863283584247659)⟩, ⟨24801,.quadratic (2863206738399380)⟩, ⟨24802,.quadratic (2863141402810824)⟩, ⟨24803,.quadratic (2863064698368433)⟩, ⟨24804,.quadratic (2863027150035252)⟩, ⟨24805,.quadratic (2862950643853078)⟩, ⟨24806,.quadratic (2862885537176866)⟩, ⟨24807,.quadratic (2862809011414255)⟩, ⟨24808,.quadratic (2862838713333860)⟩, ⟨24809,.quadratic (2862762134109811)⟩, ⟨24810,.quadratic (2862697977440712)⟩, ⟨24811,.quadratic (2862621541307421)⟩, ⟨24812,.quadratic (2862583048028925)⟩, ⟨24813,.quadratic (2862506809185015)⟩, ⟨24814,.quadratic (2862443448747754)⟩, ⟨24815,.quadratic (2862367353917423)⟩, ⟨24816,.quadratic (2862330181933312)⟩, ⟨24817,.quadratic (2862254284450863)⟩, ⟨24818,.quadratic (2862192047861088)⟩, ⟨24819,.quadratic (2862116132823164)⟩, ⟨24820,.quadratic (2862144503202045)⟩, ⟨24821,.quadratic (2862068532425210)⟩, ⟨24822,.quadratic (2862006357891209)⟩, ⟨24823,.quadratic (2861930533031114)⟩, ⟨24824,.quadratic (2861892413400640)⟩, ⟨24825,.quadratic (2861816784534405)⟩, ⟨24826,.quadratic (2861756301026851)⟩, ⟨24827,.quadratic (2861680819615289)⟩, ⟨24828,.quadratic (2861643087432047)⟩, ⟨24829,.quadratic (2861567801660872)⟩, ⟨24830,.quadratic (2861507558959174)⟩, ⟨24831,.quadratic (2861432258796803)⟩, ⟨24832,.quadratic (2861460228645867)⟩, ⟨24833,.quadratic (2861384870617424)⟩, ⟨24834,.quadratic (2861325580451147)⟩, ⟨24835,.quadratic (2861250371628369)⟩, ⟨24836,.quadratic (2861211686848369)⟩, ⟨24837,.quadratic (2861136672179979)⟩, ⟨24838,.quadratic (2861078189284628)⟩, ⟨24839,.quadratic (2861003325509073)⟩, ⟨24840,.quadratic (2860965972504985)⟩, ⟨24841,.quadratic (2860891302826276)⟩, ⟨24842,.quadratic (2860833960240415)⟩, ⟨24843,.quadratic (2860759279480095)⟩, ⟨24844,.quadratic (2860785903917916)⟩, ⟨24845,.quadratic (2860711162159783)⟩, ⟨24846,.quadratic (2860653888426365)⟩, ⟨24847,.quadratic (2860579300075539)⟩, ⟨24848,.quadratic (2860540992543176)⟩, ⟨24849,.quadratic (2860466596766117)⟩, ⟨24850,.quadratic (2860411033009439)⟩, ⟨24851,.quadratic (2860336791996937)⟩, ⟨24852,.quadratic (2860298874569974)⟩, ⟨24853,.quadratic (2860224825808228)⟩, ⟨24854,.quadratic (2860169510220223)⟩, ⟨24855,.quadratic (2860095453385008)⟩, ⟨24856,.quadratic (2860121672632752)⟩, ⟨24857,.quadratic (2860047552923604)⟩, ⟨24858,.quadratic (2859993208372539)⟩, ⟨24859,.quadratic (2859919245404681)⟩, ⟨24860,.quadratic (2859880368324338)⟩, ⟨24861,.quadratic (2859806596655160)⟩, ⟨24862,.quadratic (2859753072500246)⟩, ⟨24863,.quadratic (2859679458133660)⟩, ⟨24864,.quadratic (2859641923952734)⟩, ⟨24865,.quadratic (2859568501609218)⟩, ⟨24866,.quadratic (2859516131018573)⟩, ⟨24867,.quadratic (2859442701542317)⟩, ⟨24868,.quadratic (2859467560502513)⟩, ⟨24869,.quadratic (2859394066910180)⟩, ⟨24870,.quadratic (2859341769673984)⟩, ⟨24871,.quadratic (2859268434179905)⟩, ⟨24872,.quadratic (2859229937112757)⟩, ⟨24873,.quadratic (2859156793324164)⟩, ⟨24874,.quadratic (2859106224863146)⟩, ⟨24875,.quadratic (2859033239971712)⟩, ⟨24876,.quadratic (2858995134538545)⟩, ⟨24877,.quadratic (2858922341238221)⟩, ⟨24878,.quadratic (2858872032589575)⟩, ⟨24879,.quadratic (2858799233434542)⟩, ⟨24880,.quadratic (2858823680221263)⟩, ⟨24881,.quadratic (2858750816256191)⟩, ⟨24882,.quadratic (2858701484711176)⟩, ⟨24883,.quadratic (2858628780675728)⟩, ⟨24884,.quadratic (2858589705828800)⟩, ⟨24885,.quadratic (2858517192935673)⟩, ⟨24886,.quadratic (2858468692486449)⟩, ⟨24887,.quadratic (2858396340238149)⟩, ⟨24888,.quadratic (2858358618875043)⟩, ⟨24889,.quadratic (2858286458505683)⟩, ⟨24890,.quadratic (2858239131481999)⟩, ⟨24891,.quadratic (2858166966513744)⟩, ⟨24892,.quadratic (2858190037537444)⟩, ⟨24893,.quadratic (2858117807082062)⟩, ⟨24894,.quadratic (2858070555348021)⟩, ⟨24895,.quadratic (2857998486403379)⟩, ⟨24896,.quadratic (2857959793803067)⟩, ⟨24897,.quadratic (2857887916809914)⟩, ⟨24898,.quadratic (2857842411459230)⟩, ⟨24899,.quadratic (2857770696733046)⟩, ⟨24900,.quadratic (2857732398230604)⟩, ⟨24901,.quadratic (2857660875615514)⟩, ⟨24902,.quadratic (2857615640344984)⟩, ⟨24903,.quadratic (2857544114079390)⟩, ⟨24904,.quadratic (2857566770614067)⟩, ⟨24905,.quadratic (2857495178798399)⟩, ⟨30329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21298,.truncation 3⟩, ⟨27520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17687,.truncation 4⟩, ⟨23528,.truncation 2⟩, ⟨24711,.neighbor⟩, ⟨24906,.truncation 2⟩, ⟨31129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20160,.truncation 3⟩, ⟨21298,.neighbor⟩, ⟨27133,.truncation 1⟩, ⟨27520,.neighbor⟩, ⟨28320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17687,.truncation 4⟩, ⟨23528,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20146,.truncation 3⟩, ⟨21298,.neighbor⟩, ⟨27133,.truncation 1⟩, ⟨28320,.neighbor⟩, ⟨28512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17686,.truncation 4⟩, ⟨23528,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20066,.truncation 3⟩, ⟨21298,.neighbor⟩, ⟨27133,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1414

private def plans : List Plan := [⟨Stage1413.overrides,Stage1413.pieces⟩, ⟨Stage1414.overrides,Stage1414.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1414 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3605 (ordinaryHeadBands% 3605,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1412 Rebate800OrdinaryScanReads1410To1412.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1412<headSlot k) (high : headSlot k≤1414) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1413 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1414 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1413=3605 by decide +kernel] at lower
  rw [show firstHeadScore 1414=3609 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3605≤k := lower.trans starts
  have beforeEnd : k<3617 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1412 1414
    Rebate800OrdinaryScanReads1410To1412.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1412To1414

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1414To1416

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1415

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17671,.truncation 4⟩, ⟨24699,.truncation 2⟩, ⟨24700,.quadratic (2869372716177015)⟩, ⟨24701,.quadratic (2869291354256972)⟩, ⟨24702,.quadratic (2869210052131850)⟩, ⟨24703,.quadratic (2869128815116791)⟩, ⟨24704,.quadratic (2869089559555465)⟩, ⟨24705,.quadratic (2869008520935817)⟩, ⟨24706,.quadratic (2868927543103802)⟩, ⟨24707,.quadratic (2868846629957347)⟩, ⟨24708,.quadratic (2868809498455561)⟩, ⟨24709,.quadratic (2868728652672210)⟩, ⟨24710,.quadratic (2868647843579419)⟩, ⟨24711,.quadratic (2868567098627360)⟩, ⟨24712,.quadratic (2868602358484307)⟩, ⟨24713,.quadratic (2868521566614081)⟩, ⟨24714,.quadratic (2868440836459221)⟩, ⟨24715,.quadratic (2868360170610351)⟩, ⟨24716,.quadratic (2868323404422071)⟩, ⟨24717,.quadratic (2868242938344671)⟩, ⟨24718,.quadratic (2868162535050540)⟩, ⟨24719,.quadratic (2868082195482847)⟩, ⟨24720,.quadratic (2868045806755308)⟩, ⟨24721,.quadratic (2867965536074199)⟩, ⟨24722,.quadratic (2867885302647026)⟩, ⟨24723,.quadratic (2867805132534491)⟩, ⟨24724,.quadratic (2867841293656526)⟩, ⟨24725,.quadratic (2867761076663454)⟩, ⟨24726,.quadratic (2867681782892247)⟩, ⟨24727,.quadratic (2867601693700653)⟩, ⟨24728,.quadratic (2867564814645992)⟩, ⟨24729,.quadratic (2867484925043661)⟩, ⟨24730,.quadratic (2867405960690877)⟩, ⟨24731,.quadratic (2867326199188061)⟩, ⟨24732,.quadratic (2867290604357207)⟩, ⟨24733,.quadratic (2867210913381386)⟩, ⟨24734,.quadratic (2867132981972406)⟩, ⟨24735,.quadratic (2867053391484421)⟩, ⟨24736,.quadratic (2867088695344978)⟩, ⟨24737,.quadratic (2867009057207886)⟩, ⟨24738,.quadratic (2866931209145874)⟩, ⟨24739,.quadratic (2866851700396551)⟩, ⟨24740,.quadratic (2866815184705278)⟩, ⟨24741,.quadratic (2866735875613176)⟩, ⟨24742,.quadratic (2866659653949478)⟩, ⟨24743,.quadratic (2866580475469108)⟩, ⟨24744,.quadratic (2866544340540889)⟩, ⟨24745,.quadratic (2866465233566914)⟩, ⟨24746,.quadratic (2866389188176414)⟩, ⟨24747,.quadratic (2866310181557531)⟩, ⟨24748,.quadratic (2866345102815020)⟩, ⟨24749,.quadratic (2866266047905208)⟩, ⟨24750,.quadratic (2866190952347345)⟩, ⟨24751,.quadratic (2866112029284592)⟩, ⟨24752,.quadratic (2866074969015217)⟩, ⟨24753,.quadratic (2865996245172345)⟩, ⟨24754,.quadratic (2865921918827502)⟩, ⟨24755,.quadratic (2865843327515781)⟩, ⟨24756,.quadratic (2865807562669645)⟩, ⟨24757,.quadratic (2865729171193521)⟩, ⟨24758,.quadratic (2865655927513520)⟩, ⟨24759,.quadratic (2865577510070283)⟩, ⟨24760,.quadratic (2865611134223303)⟩, ⟨24761,.quadratic (2865532667384425)⟩, ⟨24762,.quadratic (2865459480563804)⟩, ⟨24763,.quadratic (2865381147818931)⟩, ⟨24764,.quadratic (2865344455739704)⟩, ⟨24765,.quadratic (2865266322312829)⟩, ⟨24766,.quadratic (2865194784133976)⟩, ⟨24767,.quadratic (2865116785814043)⟩, ⟨24768,.quadratic (2865080476868092)⟩, ⟨24769,.quadratic (2865002677730674)⟩, ⟨24770,.quadratic (2864931357369955)⟩, ⟨24771,.quadratic (2864853534189762)⟩, ⟨24772,.quadratic (2864886772316339)⟩, ⟨24773,.quadratic (2864808899109403)⟩, ⟨24774,.quadratic (2864738508979955)⟩, ⟨24775,.quadratic (2864660772115676)⟩, ⟨24776,.quadratic (2864623531150183)⟩, ⟨24777,.quadratic (2864545993026739)⟩, ⟨24778,.quadratic (2864476383200883)⟩, ⟨24779,.quadratic (2864398982483677)⟩, ⟨24780,.quadratic (2864363047772824)⟩, ⟨24781,.quadratic (2864285846366753)⟩, ⟨24782,.quadratic (2864217332921702)⟩, ⟨24783,.quadratic (2864140109416453)⟩, ⟨24784,.quadratic (2864172039288712)⟩, ⟨24785,.quadratic (2864094764445623)⟩, ⟨24786,.quadratic (2864026313090167)⟩, ⟨24787,.quadratic (2863949176548171)⟩, ⟨24788,.quadratic (2863912307793453)⟩, ⟨24789,.quadratic (2863835370254455)⟩, ⟨24790,.quadratic (2863768583014686)⟩, ⟨24791,.quadratic (2863691785181018)⟩, ⟨24792,.quadratic (2863655302399249)⟩, ⟨24793,.quadratic (2863578703446254)⟩, ⟨24794,.quadratic (2863512139487435)⟩, ⟨24795,.quadratic (2863435520392016)⟩, ⟨24796,.quadratic (2863467060297539)⟩, ⟨24797,.quadratic (2863390389154352)⟩, ⟨24798,.quadratic (2863324773721200)⟩, ⟨24799,.quadratic (2863248243724103)⟩, ⟨24800,.quadratic (2863210823320250)⟩, ⟨24801,.quadratic (2863134491786502)⟩, ⟨24802,.quadratic (2863069671039984)⟩, ⟨24803,.quadratic (2862993481307260)⟩, ⟨24804,.quadratic (2862957378311845)⟩, ⟨24805,.quadratic (2862881387252883)⟩, ⟨24806,.quadratic (2862817679780276)⟩, ⟨24807,.quadratic (2862741669692308)⟩, ⟨24808,.quadratic (2862771886707386)⟩, ⟨24809,.quadratic (2862695823026280)⟩, ⟨24810,.quadratic (2862632182311038)⟩, ⟨24811,.quadratic (2862556261958685)⟩, ⟨24812,.quadratic (2862519218125130)⟩, ⟨24813,.quadratic (2862443495490781)⟩, ⟨24814,.quadratic (2862381536687293)⟩, ⟨24815,.quadratic (2862305958796147)⟩, ⟨24816,.quadratic (2862269303061211)⟩, ⟨24817,.quadratic (2862193922283522)⟩, ⟨24818,.quadratic (2862132202876740)⟩, ⟨24819,.quadratic (2862056804841543)⟩, ⟨24820,.quadratic (2862086628439945)⟩, ⟨24821,.quadratic (2862011174866110)⟩, ⟨24822,.quadratic (2861950406056409)⟩, ⟨24823,.quadratic (2861875099093280)⟩, ⟨24824,.quadratic (2861837496628901)⟩, ⟨24825,.quadratic (2861762385357771)⟩, ⟨24826,.quadratic (2861702419784916)⟩, ⟨24827,.quadratic (2861627456519084)⟩, ⟨24828,.quadratic (2861591181678819)⟩, ⟨24829,.quadratic (2861516414094016)⟩, ⟨24830,.quadratic (2861457575930876)⟩, ⟨24831,.quadratic (2861382795285452)⟩, ⟨24832,.quadratic (2861411283875705)⟩, ⟨24833,.quadratic (2861336444843939)⟩, ⟨24834,.quadratic (2861277674271061)⟩, ⟨24835,.quadratic (2861202985512197)⟩, ⟨24836,.quadratic (2861165762792468)⟩, ⟨24837,.quadratic (2861091268119137)⟩, ⟨24838,.quadratic (2861034200779472)⟩, ⟨24839,.quadratic (2860959858362145)⟩, ⟨24840,.quadratic (2860923025835613)⟩, ⟨24841,.quadratic (2860848876973791)⟩, ⟨24842,.quadratic (2860792055535266)⟩, ⟨24843,.quadratic (2860717896520566)⟩, ⟨24844,.quadratic (2860745987733813)⟩, ⟨24845,.quadratic (2860671767815130)⟩, ⟨24846,.quadratic (2860615911675650)⟩, ⟨24847,.quadratic (2860541846266726)⟩, ⟨24848,.quadratic (2860504061028156)⟩, ⟨24849,.quadratic (2860430187919747)⟩, ⟨24850,.quadratic (2860375147053876)⟩, ⟨24851,.quadratic (2860301429276839)⟩, ⟨24852,.quadratic (2860264983118451)⟩, ⟨24853,.quadratic (2860191458048536)⟩, ⟨24854,.quadratic (2860137564187670)⟩, ⟨24855,.quadratic (2860064031539332)⟩, ⟨24856,.quadratic (2860090774567475)⟩, ⟨24857,.quadratic (2860017179214282)⟩, ⟨24858,.quadratic (2859963359035051)⟩, ⟨24859,.quadratic (2859889920154218)⟩, ⟨24860,.quadratic (2859852518381940)⟩, ⟨24861,.quadratic (2859779271516383)⟩, ⟨24862,.quadratic (2859727171855935)⟩, ⟨24863,.quadratic (2859654082408121)⟩, ⟨24864,.quadratic (2859617072734481)⟩, ⟨24865,.quadratic (2859544175756929)⟩, ⟨24866,.quadratic (2859492330361658)⟩, ⟨24867,.quadratic (2859419425905416)⟩, ⟨24868,.quadratic (2859445763899650)⟩, ⟨24869,.quadratic (2859372796238903)⟩, ⟨24870,.quadratic (2859321928067232)⟩, ⟨24871,.quadratic (2859249118693734)⟩, ⟨24872,.quadratic (2859211147170481)⟩, ⟨24873,.quadratic (2859138529624636)⟩, ⟨24874,.quadratic (2859088487511206)⟩, ⟨24875,.quadratic (2859016028773182)⟩, ⟨24876,.quadratic (2858979406266371)⟩, ⟨24877,.quadratic (2858907139760085)⟩, ⟨24878,.quadratic (2858858261546993)⟩, ⟨24879,.quadratic (2858785989462123)⟩, ⟨24880,.quadratic (2858810963127810)⟩, ⟨24881,.quadratic (2858738626615596)⟩, ⟨24882,.quadratic (2858689823020282)⟩, ⟨24883,.quadratic (2858617646467091)⟩, ⟨24884,.quadratic (2858580059193158)⟩, ⟨24885,.quadratic (2858508074819539)⟩, ⟨24886,.quadratic (2858461011246786)⟩, ⟨24887,.quadratic (2858389187732126)⟩, ⟨24888,.quadratic (2858351995026650)⟩, ⟨24889,.quadratic (2858280364015580)⟩, ⟨24890,.quadratic (2858233566380295)⟩, ⟨24891,.quadratic (2858161930591003)⟩, ⟨24892,.quadratic (2858186494210016)⟩, ⟨24893,.quadratic (2858114793817989)⟩, ⟨24894,.quadratic (2858068983327934)⟩, ⟨24895,.quadratic (2857997444937605)⟩, ⟨24896,.quadratic (2857959283075703)⟩, ⟨30325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21285,.truncation 3⟩, ⟨27512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17670,.truncation 4⟩, ⟨23516,.truncation 2⟩, ⟨24699,.neighbor⟩, ⟨24897,.truncation 2⟩, ⟨31125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20145,.truncation 3⟩, ⟨21285,.neighbor⟩, ⟨27125,.truncation 1⟩, ⟨27512,.neighbor⟩, ⟨28312,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17669,.truncation 4⟩, ⟨23516,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20130,.truncation 3⟩, ⟨21285,.neighbor⟩, ⟨27125,.truncation 1⟩, ⟨28312,.neighbor⟩, ⟨28506,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17668,.truncation 4⟩, ⟨23516,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32725,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20050,.truncation 3⟩, ⟨20051,.neighbor⟩, ⟨20052,.truncation 3⟩, ⟨20053,.neighbor⟩, ⟨20055,.truncation 3⟩, ⟨20058,.neighbor⟩, ⟨20059,.truncation 3⟩, ⟨21285,.neighbor⟩, ⟨27125,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1415

namespace Stage1416

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨17653,.truncation 4⟩, ⟨24687,.truncation 2⟩, ⟨24688,.quadratic (2870005514036468)⟩, ⟨24689,.quadratic (2869924076812933)⟩, ⟨24690,.quadratic (2869842697893698)⟩, ⟨24691,.quadratic (2869761385119623)⟩, ⟨24692,.quadratic (2869721893176991)⟩, ⟨24693,.quadratic (2869640778481583)⟩, ⟨24694,.quadratic (2869559722876566)⟩, ⟨24695,.quadratic (2869478732864086)⟩, ⟨24696,.quadratic (2869441356878311)⟩, ⟨24697,.quadratic (2869360432486947)⟩, ⟨24698,.quadratic (2869279545079980)⟩, ⟨24699,.quadratic (2869198722479888)⟩, ⟨24700,.quadratic (2869234479295765)⟩, ⟨24701,.quadratic (2869153610506135)⟩, ⟨24702,.quadratic (2869072801574811)⟩, ⟨24703,.quadratic (2868992057973796)⟩, ⟨24704,.quadratic (2868955045466833)⟩, ⟨24705,.quadratic (2868874501142457)⟩, ⟨24706,.quadratic (2868794017698456)⟩, ⟨24707,.quadratic (2868713599136997)⟩, ⟨24708,.quadratic (2868676962591326)⟩, ⟨24709,.quadratic (2868596611550945)⟩, ⟨24710,.quadratic (2868516297389981)⟩, ⟨24711,.quadratic (2868436047613069)⟩, ⟨24712,.quadratic (2868473557392288)⟩, ⟨24713,.quadratic (2868393261516646)⟩, ⟨24714,.quadratic (2868313027607106)⟩, ⟨24715,.quadratic (2868232858347873)⟩, ⟨24716,.quadratic (2868196588911453)⟩, ⟨24717,.quadratic (2868116619484673)⟩, ⟨24718,.quadratic (2868036713075031)⟩, ⟨24719,.quadratic (2867956870570565)⟩, ⟨24720,.quadratic (2867921881294395)⟩, ⟨24721,.quadratic (2867842108278179)⟩, ⟨24722,.quadratic (2867763230876335)⟩, ⟨24723,.quadratic (2867683558868630)⟩, ⟨24724,.quadratic (2867720218380413)⟩, ⟨24725,.quadratic (2867640499651652)⟩, ⟨24726,.quadratic (2867561704352670)⟩, ⟨24727,.quadratic (2867482113699755)⟩, ⟨24728,.quadratic (2867446638313793)⟩, ⟨24729,.quadratic (2867367247653752)⟩, ⟨24730,.quadratic (2867289642035171)⟩, ⟨24731,.quadratic (2867210380282474)⟩, ⟨24732,.quadratic (2867175285512962)⟩, ⟨24733,.quadratic (2867096094355809)⟩, ⟨24734,.quadratic (2867018663172422)⟩, ⟨24735,.quadratic (2866939572982630)⟩, ⟨24736,.quadratic (2866976285046290)⟩, ⟨24737,.quadratic (2866897147716539)⟩, ⟨24738,.quadratic (2866820662409471)⟩, ⟨24739,.quadratic (2866741655311268)⟩, ⟨24740,.quadratic (2866705641413114)⟩, ⟨24741,.quadratic (2866626834014927)⟩, ⟨24742,.quadratic (2866551114511330)⟩, ⟨24743,.quadratic (2866472438131369)⟩, ⟨24744,.quadratic (2866437716001041)⟩, ⟨24745,.quadratic (2866359111812345)⟩, ⟨24746,.quadratic (2866284431645988)⟩, ⟨24747,.quadratic (2866205928404010)⟩, ⟨24748,.quadratic (2866241353123587)⟩, ⟨24749,.quadratic (2866162801798402)⟩, ⟨24750,.quadratic (2866088210300374)⟩, ⟨24751,.quadratic (2866009791130730)⟩, ⟨24752,.quadratic (2865974148203351)⟩, ⟨24753,.quadratic (2865895928886603)⟩, ⟨24754,.quadratic (2865822976304078)⟩, ⟨24755,.quadratic (2865744890358863)⟩, ⟨24756,.quadratic (2865709630843040)⟩, ⟨24757,.quadratic (2865631744821820)⟩, ⟨24758,.quadratic (2865559007239746)⟩, ⟨24759,.quadratic (2865481095657983)⟩, ⟨24760,.quadratic (2865516141429132)⟩, ⟨24761,.quadratic (2865438180940830)⟩, ⟨24762,.quadratic (2865366374016526)⟩, ⟨24763,.quadratic (2865288548306867)⟩, ⟨24764,.quadratic (2865252362867961)⟩, ⟨24765,.quadratic (2865174736585987)⟩, ⟨24766,.quadratic (2865103706294915)⟩, ⟨24767,.quadratic (2865026215484899)⟩, ⟨24768,.quadratic (2864991332450252)⟩, ⟨24769,.quadratic (2864914041467057)⟩, ⟨24770,.quadratic (2864844100130876)⟩, ⟨24771,.quadratic (2864766785867414)⟩, ⟨24772,.quadratic (2864800532519637)⟩, ⟨24773,.quadratic (2864723168384395)⟩, ⟨24774,.quadratic (2864653288042099)⟩, ⟨24775,.quadratic (2864576060537411)⟩, ⟨24776,.quadratic (2864540250044237)⟩, ⟨24777,.quadratic (2864463221817504)⟩, ⟨24778,.quadratic (2864394996338023)⟩, ⟨24779,.quadratic (2864318106049440)⟩, ⟨24780,.quadratic (2864282681484874)⟩, ⟨24781,.quadratic (2864205990830280)⟩, ⟨24782,.quadratic (2864137988612748)⟩, ⟨24783,.quadratic (2864061276113620)⟩, ⟨24784,.quadratic (2864094641009142)⟩, ⟨24785,.quadratic (2864017877970577)⟩, ⟨24786,.quadratic (2863950814384109)⟩, ⟨24787,.quadratic (2863874190254924)⟩, ⟨24788,.quadratic (2863837833601344)⟩, ⟨24789,.quadratic (2863761408761453)⟩, ⟨24790,.quadratic (2863695134864559)⟩, ⟨24791,.quadratic (2863618850170161)⟩, ⟨24792,.quadratic (2863583807347308)⟩, ⟨24793,.quadratic (2863507722170378)⟩, ⟨24794,.quadratic (2863442552432050)⟩, ⟨24795,.quadratic (2863366447763798)⟩, ⟨24796,.quadratic (2863398501614047)⟩, ⟨24797,.quadratic (2863322344975599)⟩, ⟨24798,.quadratic (2863257244281479)⟩, ⟨24799,.quadratic (2863181228964718)⟩, ⟨24800,.quadratic (2863145252834257)⟩, ⟨24801,.quadratic (2863069436311709)⟩, ⟨24802,.quadratic (2863006013699322)⟩, ⟨24803,.quadratic (2862930339578616)⟩, ⟨24804,.quadratic (2862894751684571)⟩, ⟨24805,.quadratic (2862819276197496)⟩, ⟨24806,.quadratic (2862756084786218)⟩, ⟨24807,.quadratic (2862680590441975)⟩, ⟨24808,.quadratic (2862712255699216)⟩, ⟨24809,.quadratic (2862636708164541)⟩, ⟨24810,.quadratic (2862574468001111)⟩, ⟨24811,.quadratic (2862499064452710)⟩, ⟨24812,.quadratic (2862462536653246)⟩, ⟨24813,.quadratic (2862387330475114)⟩, ⟨24814,.quadratic (2862325888619560)⟩, ⟨24815,.quadratic (2862250827599139)⟩, ⟨24816,.quadratic (2862215624003562)⟩, ⟨24817,.quadratic (2862140760212455)⟩, ⟨24818,.quadratic (2862080445412534)⟩, ⟨24819,.quadratic (2862005565395720)⟩, ⟨24820,.quadratic (2862035906231347)⟩, ⟨24821,.quadratic (2861960970187019)⟩, ⟨24822,.quadratic (2861900719429398)⟩, ⟨24823,.quadratic (2861825930945433)⟩, ⟨24824,.quadratic (2861789785103870)⟩, ⟨24825,.quadratic (2861715192327343)⟩, ⟨24826,.quadratic (2861656630657112)⟩, ⟨24827,.quadratic (2861582187196170)⟩, ⟨24828,.quadratic (2861546431267399)⟩, ⟨24829,.quadratic (2861472182903434)⟩, ⟨24830,.quadratic (2861413864601296)⟩, ⟨24831,.quadratic (2861339604281079)⟩, ⟨24832,.quadratic (2861369554115615)⟩, ⟨24833,.quadratic (2861295235245389)⟩, ⟨24834,.quadratic (2861237879302673)⟩, ⟨24835,.quadratic (2861163712069417)⟩, ⟨24836,.quadratic (2861127010164475)⟩, ⟨24837,.quadratic (2861053036603810)⟩, ⟨24838,.quadratic (2860996490602789)⟩, ⟨24839,.quadratic (2860922670088913)⟩, ⟨24840,.quadratic (2860887303373933)⟩, ⟨24841,.quadratic (2860813676556506)⟩, ⟨24842,.quadratic (2860758271982427)⟩, ⟨24843,.quadratic (2860684636047318)⟩, ⟨24844,.quadratic (2860713249776416)⟩, ⟨24845,.quadratic (2860639552870247)⟩, ⟨24846,.quadratic (2860584219931310)⟩, ⟨24847,.quadratic (2860510677739293)⟩, ⟨24848,.quadratic (2860474362780688)⟩, ⟨24849,.quadratic (2860401013431791)⟩, ⟨24850,.quadratic (2860347393260360)⟩, ⟨24851,.quadratic (2860274199447555)⟩, ⟨24852,.quadratic (2860238276714783)⟩, ⟨24853,.quadratic (2860165275751880)⟩, ⟨24854,.quadratic (2860111906031318)⟩, ⟨24855,.quadratic (2860038897210404)⟩, ⟨24856,.quadratic (2860067114295377)⟩, ⟨24857,.quadratic (2859994043672563)⟩, ⟨24858,.quadratic (2859941646800469)⟩, ⟨24859,.quadratic (2859868732651821)⟩, ⟨24860,.quadratic (2859831855263260)⟩, ⟨24861,.quadratic (2859759133618897)⟩, ⟨24862,.quadratic (2859707558988565)⟩, ⟨24863,.quadratic (2859634994518511)⟩, ⟨24864,.quadratic (2859599462623866)⟩, ⟨24865,.quadratic (2859527091272149)⟩, ⟨24866,.quadratic (2859476673837912)⟩, ⟨24867,.quadratic (2859404295355527)⟩, ⟨24868,.quadratic (2859431158762168)⟩, ⟨24869,.quadratic (2859358717178074)⟩, ⟨24870,.quadratic (2859308375381453)⟩, ⟨24871,.quadratic (2859236092062615)⟩, ⟨24872,.quadratic (2859199602481096)⟩, ⟨24873,.quadratic (2859127511910974)⟩, ⟨24874,.quadratic (2859078899515073)⟩, ⟨24875,.quadratic (2859006968062977)⟩, ⟨24876,.quadratic (2858970872650709)⟩, ⟨24877,.quadratic (2858899133895969)⟩, ⟨24878,.quadratic (2858850783742030)⟩, ⟨24879,.quadratic (2858779039335292)⟩, ⟨24880,.quadratic (2858805499853599)⟩, ⟨24881,.quadratic (2858733692160609)⟩, ⟨24882,.quadratic (2858686324565288)⟩, ⟨24883,.quadratic (2858614676985148)⟩, ⟨24884,.quadratic (2858577618679747)⟩, ⟨24885,.quadratic (2858506163664047)⟩, ⟨24886,.quadratic (2858459629548703)⟩, ⟨24887,.quadratic (2858388335594720)⟩, ⟨30321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21271,.truncation 3⟩, ⟨27504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨17653,.truncation 4⟩, ⟨23504,.truncation 2⟩, ⟨24687,.neighbor⟩, ⟨24887,.truncation 2⟩, ⟨31121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20129,.truncation 3⟩, ⟨21271,.neighbor⟩, ⟨27117,.truncation 1⟩, ⟨27504,.neighbor⟩, ⟨28304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨17653,.truncation 4⟩, ⟨23504,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨31921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20116,.truncation 3⟩, ⟨20127,.neighbor⟩, ⟨20128,.truncation 3⟩, ⟨21271,.neighbor⟩, ⟨27117,.truncation 1⟩, ⟨28304,.neighbor⟩, ⟨28502,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨17652,.truncation 4⟩, ⟨23504,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20038,.truncation 3⟩, ⟨20042,.neighbor⟩, ⟨20045,.truncation 3⟩, ⟨21271,.neighbor⟩, ⟨27117,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1416

private def plans : List Plan := [⟨Stage1415.overrides,Stage1415.pieces⟩, ⟨Stage1416.overrides,Stage1416.pieces⟩]

def packed := Rebate800OrdinaryBoundary1416.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3613 (ordinaryHeadBands% 3613,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1414 Rebate800OrdinaryScanReads1412To1414.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1414<headSlot k) (high : headSlot k≤1416) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1415 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1416 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1415=3613 by decide +kernel] at lower
  rw [show firstHeadScore 1416=3617 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3613≤k := lower.trans starts
  have beforeEnd : k<3625 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1414 1416
    Rebate800OrdinaryScanReads1412To1414.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1414To1416

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1384To1416

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1384 1416 Rebate800OrdinaryBoundary1384.packed Rebate800OrdinaryBoundary1416.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1384To1386.block).append Rebate800OrdinaryScanReads1386To1388.block).append Rebate800OrdinaryScanReads1388To1390.block).append Rebate800OrdinaryScanReads1390To1392.block).append Rebate800OrdinaryScanReads1392To1394.block).append Rebate800OrdinaryScanReads1394To1396.block).append Rebate800OrdinaryScanReads1396To1398.block).append Rebate800OrdinaryScanReads1398To1400.block).append Rebate800OrdinaryScanReads1400To1402.block).append Rebate800OrdinaryScanReads1402To1404.block).append Rebate800OrdinaryScanReads1404To1406.block).append Rebate800OrdinaryScanReads1406To1408.block).append Rebate800OrdinaryScanReads1408To1410.block).append Rebate800OrdinaryScanReads1410To1412.block).append Rebate800OrdinaryScanReads1412To1414.block).append Rebate800OrdinaryScanReads1414To1416.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1384To1416

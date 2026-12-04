import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1352
import OppermannP2.HalfTerminalQuadraticRebate800StageReadData
import OppermannP2.HalfTerminalQuadraticRebate800BandTape
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage
import OppermannP2.FiniteTerminalHead.OrdinaryBoundary1384

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1352To1354

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1353

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18757,.truncation 4⟩, ⟨25443,.truncation 2⟩, ⟨25444,.quadratic (2828439120280298)⟩, ⟨25445,.quadratic (2828363817431384)⟩, ⟨25446,.quadratic (2828322334109230)⟩, ⟨25447,.quadratic (2828268266669613)⟩, ⟨25448,.quadratic (2828193227627335)⟩, ⟨25449,.quadratic (2828118326405893)⟩, ⟨25450,.quadratic (2828076203357715)⟩, ⟨25451,.quadratic (2828022593673507)⟩, ⟨25452,.quadratic (2827949121596790)⟩, ⟨25453,.quadratic (2827874623146332)⟩, ⟨25454,.quadratic (2827833978493737)⟩, ⟨25455,.quadratic (2827780587112839)⟩, ⟨25456,.quadratic (2827725232421622)⟩, ⟨25457,.quadratic (2827650644336709)⟩, ⟨25458,.quadratic (2827608379990708)⟩, ⟨25459,.quadratic (2827556764392166)⟩, ⟨25460,.quadratic (2827483611404609)⟩, ⟨25461,.quadratic (2827409427752598)⟩, ⟨25462,.quadratic (2827369257809129)⟩, ⟨25463,.quadratic (2827316445627497)⟩, ⟨25464,.quadratic (2827243699179666)⟩, ⟨25465,.quadratic (2827169920955750)⟩, ⟨25466,.quadratic (2827128504156001)⟩, ⟨25467,.quadratic (2827077573148970)⟩, ⟨25468,.quadratic (2827023094662346)⟩, ⟨25469,.quadratic (2826949226065084)⟩, ⟨25470,.quadratic (2826908920253985)⟩, ⟨25471,.quadratic (2826858113840291)⟩, ⟨25472,.quadratic (2826785686385885)⟩, ⟨25473,.quadratic (2826712223501823)⟩, ⟨25474,.quadratic (2826671281066716)⟩, ⟨25475,.quadratic (2826620927810061)⟩, ⟨25476,.quadratic (2826550084437867)⟩, ⟨25477,.quadratic (2826477027941155)⟩, ⟨25478,.quadratic (2826437585613479)⟩, ⟨25479,.quadratic (2826387453333428)⟩, ⟨25480,.quadratic (2826332680628168)⟩, ⟨25481,.quadratic (2826259534271953)⟩, ⟨25482,.quadratic (2826218461227695)⟩, ⟨25483,.quadratic (2826170124906471)⟩, ⟨25484,.quadratic (2826099607206965)⟩, ⟨25485,.quadratic (2826026868600257)⟩, ⟨25486,.quadratic (2825987913546204)⟩, ⟨30573,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22123,.truncation 3⟩, ⟨28008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18756,.truncation 4⟩, ⟨24259,.truncation 2⟩, ⟨25443,.neighbor⟩, ⟨25486,.truncation 2⟩, ⟨31373,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21057,.truncation 3⟩, ⟨22123,.neighbor⟩, ⟨27620,.truncation 1⟩, ⟨28008,.neighbor⟩, ⟨28808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18755,.truncation 4⟩, ⟨24259,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32173,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21056,.truncation 3⟩, ⟨22123,.neighbor⟩, ⟨27620,.truncation 1⟩, ⟨28808,.neighbor⟩, ⟨28849,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18755,.truncation 4⟩, ⟨24259,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32973,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨21008,.truncation 3⟩, ⟨22123,.neighbor⟩, ⟨27620,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1353

namespace Stage1354

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18740,.truncation 4⟩, ⟨25431,.truncation 2⟩, ⟨25432,.quadratic (2829125141708518)⟩, ⟨25433,.quadratic (2829049719035299)⟩, ⟨25434,.quadratic (2829007968331400)⟩, ⟨25435,.quadratic (2828953707927838)⟩, ⟨25436,.quadratic (2828878544262136)⟩, ⟨25437,.quadratic (2828803521503545)⟩, ⟨25438,.quadratic (2828762754988263)⟩, ⟨25439,.quadratic (2828707297752778)⟩, ⟨25440,.quadratic (2828633694195277)⟩, ⟨25441,.quadratic (2828559072732172)⟩, ⟨25442,.quadratic (2828518173553096)⟩, ⟨25443,.quadratic (2828464573994895)⟩, ⟨25444,.quadratic (2828410103727816)⟩, ⟨25445,.quadratic (2828335391065074)⟩, ⟨25446,.quadratic (2828294495362314)⟩, ⟨25447,.quadratic (2828241018262711)⟩, ⟨25448,.quadratic (2828167730878279)⟩, ⟨25449,.quadratic (2828093421403370)⟩, ⟨25450,.quadratic (2828052981389343)⟩, ⟨25451,.quadratic (2827999964008591)⟩, ⟨25452,.quadratic (2827927082146608)⟩, ⟨25453,.quadratic (2827853176867612)⟩, ⟨25454,.quadratic (2827813122020124)⟩, ⟨25455,.quadratic (2827760323305764)⟩, ⟨25456,.quadratic (2827706725730096)⟩, ⟨25457,.quadratic (2827632731499843)⟩, ⟨25458,.quadratic (2827592159194738)⟩, ⟨25459,.quadratic (2827541137378022)⟩, ⟨25460,.quadratic (2827468575553248)⟩, ⟨25461,.quadratic (2827394986163250)⟩, ⟨25462,.quadratic (2827355407384433)⟩, ⟨25463,.quadratic (2827303188571950)⟩, ⟨25464,.quadratic (2827232203761502)⟩, ⟨25465,.quadratic (2827159020122678)⟩, ⟨25466,.quadratic (2827119303979453)⟩, ⟨25467,.quadratic (2827068967497293)⟩, ⟨25468,.quadratic (2827015080450467)⟩, ⟨25469,.quadratic (2826941806311854)⟩, ⟨25470,.quadratic (2826902091917452)⟩, ⟨25471,.quadratic (2826851880164438)⟩, ⟨25472,.quadratic (2826781219494572)⟩, ⟨25473,.quadratic (2826708351623096)⟩, ⟨25474,.quadratic (2826669111812816)⟩, ⟨25475,.quadratic (2826619354549667)⟩, ⟨25476,.quadratic (2826549103875655)⟩, ⟨25477,.quadratic (2826476643181489)⟩, ⟨30569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22110,.truncation 3⟩, ⟨28000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18740,.truncation 4⟩, ⟨24247,.truncation 2⟩, ⟨25431,.neighbor⟩, ⟨25478,.truncation 2⟩, ⟨31369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21041,.truncation 3⟩, ⟨22110,.neighbor⟩, ⟨27612,.truncation 1⟩, ⟨28000,.neighbor⟩, ⟨28800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18739,.truncation 4⟩, ⟨24247,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21041,.truncation 3⟩, ⟨22110,.neighbor⟩, ⟨27612,.truncation 1⟩, ⟨28800,.neighbor⟩, ⟨28843,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18738,.truncation 4⟩, ⟨24247,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20987,.truncation 3⟩, ⟨20988,.neighbor⟩, ⟨20992,.truncation 3⟩, ⟨22110,.neighbor⟩, ⟨27612,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1354

private def plans : List Plan := [⟨Stage1353.overrides,Stage1353.pieces⟩, ⟨Stage1354.overrides,Stage1354.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1354 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3365 (ordinaryHeadBands% 3365,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1352 Rebate800OrdinaryBoundary1352.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1352<headSlot k) (high : headSlot k≤1354) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1353 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1354 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1353=3365 by decide +kernel] at lower
  rw [show firstHeadScore 1354=3369 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3365≤k := lower.trans starts
  have beforeEnd : k<3377 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1352 1354
    Rebate800OrdinaryBoundary1352.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1352To1354

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1354To1356

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1355

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18722,.truncation 4⟩, ⟨25419,.truncation 2⟩, ⟨25420,.quadratic (2829810294880764)⟩, ⟨25421,.quadratic (2829734750505838)⟩, ⟨25422,.quadratic (2829694343138023)⟩, ⟨25423,.quadratic (2829638255092563)⟩, ⟨25424,.quadratic (2829562966701050)⟩, ⟨25425,.quadratic (2829487821036981)⟩, ⟨25426,.quadratic (2829446791610656)⟩, ⟨25427,.quadratic (2829391144866266)⟩, ⟨25428,.quadratic (2829317409124350)⟩, ⟨25429,.quadratic (2829242663350758)⟩, ⟨25430,.quadratic (2829203098095992)⟩, ⟨25431,.quadratic (2829147666264038)⟩, ⟨25432,.quadratic (2829094074502152)⟩, ⟨25433,.quadratic (2829019240259583)⟩, ⟨25434,.quadratic (2828978075478902)⟩, ⟨25435,.quadratic (2828924403780363)⟩, ⟨25436,.quadratic (2828850984335095)⟩, ⟨25437,.quadratic (2828776551243958)⟩, ⟨25438,.quadratic (2828737468077327)⟩, ⟨25439,.quadratic (2828682601184936)⟩, ⟨25440,.quadratic (2828609585970508)⟩, ⟨25441,.quadratic (2828535555303581)⟩, ⟨25442,.quadratic (2828495244609070)⟩, ⟨25443,.quadratic (2828442236088831)⟩, ⟨25444,.quadratic (2828389516514846)⟩, ⟨25445,.quadratic (2828315396399330)⟩, ⟨25446,.quadratic (2828276182574520)⟩, ⟨25447,.quadratic (2828223297900642)⟩, ⟨25448,.quadratic (2828150600433587)⟩, ⟨25449,.quadratic (2828076884205384)⟩, ⟨25450,.quadratic (2828037033700867)⟩, ⟨25451,.quadratic (2827984608693460)⟩, ⟨25452,.quadratic (2827913482253479)⟩, ⟨25453,.quadratic (2827840170530024)⟩, ⟨25454,.quadratic (2827801806134427)⟩, ⟨25455,.quadratic (2827749600901734)⟩, ⟨25456,.quadratic (2827696594040859)⟩, ⟨25457,.quadratic (2827623193554206)⟩, ⟨25458,.quadratic (2827583211819718)⟩, ⟨25459,.quadratic (2827532783185658)⟩, ⟨25460,.quadratic (2827461981149246)⟩, ⟨25461,.quadratic (2827388985773599)⟩, ⟨25462,.quadratic (2827351106117507)⟩, ⟨25463,.quadratic (2827299481756108)⟩, ⟨25464,.quadratic (2827229088122174)⟩, ⟨25465,.quadratic (2827156498790283)⟩, ⟨25466,.quadratic (2827117374081019)⟩, ⟨25467,.quadratic (2827067632371625)⟩, ⟨30565,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22096,.truncation 3⟩, ⟨27992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18721,.truncation 4⟩, ⟨24235,.truncation 2⟩, ⟨25419,.neighbor⟩, ⟨25467,.truncation 2⟩, ⟨31365,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21025,.truncation 3⟩, ⟨22096,.neighbor⟩, ⟨27604,.truncation 1⟩, ⟨27992,.neighbor⟩, ⟨28792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18721,.truncation 4⟩, ⟨24235,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32165,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21025,.truncation 3⟩, ⟨22096,.neighbor⟩, ⟨27604,.truncation 1⟩, ⟨28792,.neighbor⟩, ⟨28838,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18721,.truncation 4⟩, ⟨24235,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32965,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20977,.truncation 3⟩, ⟨22096,.neighbor⟩, ⟨27604,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1355

namespace Stage1356

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18704,.truncation 4⟩, ⟨25407,.truncation 2⟩, ⟨25408,.quadratic (2830494552935316)⟩, ⟨25409,.quadratic (2830418887859811)⟩, ⟨25410,.quadratic (2830378215384032)⟩, ⟨25411,.quadratic (2830321935621515)⟩, ⟨25412,.quadratic (2830246524474556)⟩, ⟨25413,.quadratic (2830171256946269)⟩, ⟨25414,.quadratic (2830131561123012)⟩, ⟨25415,.quadratic (2830074094056809)⟩, ⟨25416,.quadratic (2830000228918560)⟩, ⟨25417,.quadratic (2829925360107938)⟩, ⟨25418,.quadratic (2829885531073462)⟩, ⟨25419,.quadratic (2829829910306748)⟩, ⟨25420,.quadratic (2829777195598312)⟩, ⟨25421,.quadratic (2829702237833730)⟩, ⟨25422,.quadratic (2829662414443777)⟩, ⟨25423,.quadratic (2829606912877178)⟩, ⟨25424,.quadratic (2829533361658048)⟩, ⟨25425,.quadratic (2829458803827961)⟩, ⟨25426,.quadratic (2829419444034492)⟩, ⟨25427,.quadratic (2829364385835843)⟩, ⟨25428,.quadratic (2829291236524605)⟩, ⟨25429,.quadratic (2829217079612491)⟩, ⟨25430,.quadratic (2829178100505782)⟩, ⟨25431,.quadratic (2829123257914455)⟩, ⟨25432,.quadratic (2829071409580414)⟩, ⟨25433,.quadratic (2828997165613795)⟩, ⟨25434,.quadratic (2828957683745302)⟩, ⟨25435,.quadratic (2828904603085424)⟩, ⟨25436,.quadratic (2828831772397320)⟩, ⟨25437,.quadratic (2828757930901442)⟩, ⟨25438,.quadratic (2828719436360602)⟩, ⟨25439,.quadratic (2828665160628444)⟩, ⟨25440,.quadratic (2828593894433560)⟩, ⟨25441,.quadratic (2828520456388464)⟩, ⟨25442,.quadratic (2828481825981684)⟩, ⟨25443,.quadratic (2828429409594191)⟩, ⟨25444,.quadratic (2828377279629539)⟩, ⟨25445,.quadratic (2828303752462286)⟩, ⟨25446,.quadratic (2828265127866321)⟩, ⟨25447,.quadratic (2828212835267125)⟩, ⟨25448,.quadratic (2828141891393811)⟩, ⟨25449,.quadratic (2828068768203795)⟩, ⟨25450,.quadratic (2828030606254400)⟩, ⟨25451,.quadratic (2827978774541739)⟩, ⟨25452,.quadratic (2827908238357776)⟩, ⟨25453,.quadratic (2827835519808801)⟩, ⟨25454,.quadratic (2827797745767562)⟩, ⟨25455,.quadratic (2827746133644655)⟩, ⟨25456,.quadratic (2827694884923503)⟩, ⟨25457,.quadratic (2827622078299679)⟩, ⟨30561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22081,.truncation 3⟩, ⟨27984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18703,.truncation 4⟩, ⟨24223,.truncation 2⟩, ⟨25407,.neighbor⟩, ⟨25457,.truncation 2⟩, ⟨31361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨21010,.truncation 3⟩, ⟨22081,.neighbor⟩, ⟨27596,.truncation 1⟩, ⟨27984,.neighbor⟩, ⟨28784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18703,.truncation 4⟩, ⟨24223,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨21009,.truncation 3⟩, ⟨22081,.neighbor⟩, ⟨27596,.truncation 1⟩, ⟨28784,.neighbor⟩, ⟨28832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18703,.truncation 4⟩, ⟨24223,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20961,.truncation 3⟩, ⟨22081,.neighbor⟩, ⟨27596,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1356

private def plans : List Plan := [⟨Stage1355.overrides,Stage1355.pieces⟩, ⟨Stage1356.overrides,Stage1356.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1356 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3373 (ordinaryHeadBands% 3373,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1354 Rebate800OrdinaryScanReads1352To1354.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1354<headSlot k) (high : headSlot k≤1356) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1355 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1356 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1355=3373 by decide +kernel] at lower
  rw [show firstHeadScore 1356=3377 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3373≤k := lower.trans starts
  have beforeEnd : k<3385 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1354 1356
    Rebate800OrdinaryScanReads1352To1354.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1354To1356

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1356To1358

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1357

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18687,.truncation 4⟩, ⟨25395,.truncation 2⟩, ⟨25396,.quadratic (2831177914024726)⟩, ⟨25397,.quadratic (2831102129680081)⟩, ⟨25398,.quadratic (2831062788710476)⟩, ⟨25399,.quadratic (2831004705125151)⟩, ⟨25400,.quadratic (2830929173659720)⟩, ⟨25401,.quadratic (2830853785590011)⟩, ⟨25402,.quadratic (2830813827938401)⟩, ⟨25403,.quadratic (2830756186271409)⟩, ⟨25404,.quadratic (2830682194063407)⟩, ⟨25405,.quadratic (2830607203252651)⟩, ⟨25406,.quadratic (2830568706201368)⟩, ⟨25407,.quadratic (2830511270099479)⟩, ⟨25408,.quadratic (2830459424032528)⟩, ⟨25409,.quadratic (2830384343768979)⟩, ⟨25410,.quadratic (2830344253207182)⟩, ⟨25411,.quadratic (2830288558080795)⟩, ⟨25412,.quadratic (2830214877118868)⟩, ⟨25413,.quadratic (2830140195652601)⟩, ⟨25414,.quadratic (2830102171431420)⟩, ⟨25415,.quadratic (2830045290985501)⟩, ⟨25416,.quadratic (2829972010138755)⟩, ⟨25417,.quadratic (2829897728488608)⟩, ⟨25418,.quadratic (2829858483896636)⟩, ⟨25419,.quadratic (2829803450355637)⟩, ⟨25420,.quadratic (2829752471884126)⟩, ⟨25421,.quadratic (2829678102383141)⟩, ⟨25422,.quadratic (2829639947566319)⟩, ⟨25423,.quadratic (2829585035079132)⟩, ⟨25424,.quadratic (2829512070868596)⟩, ⟨25425,.quadratic (2829438102507316)⟩, ⟨25426,.quadratic (2829399329723649)⟩, ⟨25427,.quadratic (2829344861460131)⟩, ⟨25428,.quadratic (2829273454621088)⟩, ⟨25429,.quadratic (2829199888781888)⟩, ⟨25430,.quadratic (2829162591430882)⟩, ⟨25431,.quadratic (2829108339998990)⟩, ⟨25432,.quadratic (2829057080125714)⟩, ⟨25433,.quadratic (2828983427828710)⟩, ⟨25434,.quadratic (2828944534291977)⟩, ⟨25435,.quadratic (2828892044500781)⟩, ⟨25436,.quadratic (2828820961151721)⟩, ⟨25437,.quadratic (2828747711979926)⟩, ⟨25438,.quadratic (2828710896154198)⟩, ⟨25439,.quadratic (2828657212256233)⟩, ⟨25440,.quadratic (2828586535224567)⟩, ⟨25441,.quadratic (2828513689611318)⟩, ⟨25442,.quadratic (2828475647842695)⟩, ⟨25443,.quadratic (2828423823344338)⟩, ⟨25444,.quadratic (2828373445138043)⟩, ⟨25445,.quadratic (2828300510441309)⟩, ⟨25446,.quadratic (2828263572883950)⟩, ⟨25447,.quadratic (2828211873505825)⟩, ⟨25448,.quadratic (2828141519626211)⟩, ⟨30557,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22069,.truncation 3⟩, ⟨27976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18687,.truncation 4⟩, ⟨24211,.truncation 2⟩, ⟨25395,.neighbor⟩, ⟨25449,.truncation 2⟩, ⟨31357,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20994,.truncation 3⟩, ⟨22069,.neighbor⟩, ⟨27588,.truncation 1⟩, ⟨27976,.neighbor⟩, ⟨28776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18686,.truncation 4⟩, ⟨24211,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32157,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20993,.truncation 3⟩, ⟨22069,.neighbor⟩, ⟨27588,.truncation 1⟩, ⟨28776,.neighbor⟩, ⟨28826,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18685,.truncation 4⟩, ⟨24211,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32957,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20945,.truncation 3⟩, ⟨22069,.neighbor⟩, ⟨27588,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1357

namespace Stage1358

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18669,.truncation 4⟩, ⟨25383,.truncation 2⟩, ⟨25384,.quadratic (2831860374471568)⟩, ⟨25385,.quadratic (2831784470392116)⟩, ⟨25386,.quadratic (2831744863001094)⟩, ⟨25387,.quadratic (2831686604306180)⟩, ⟨25388,.quadratic (2831610954367032)⟩, ⟨25389,.quadratic (2831535445646183)⟩, ⟨25390,.quadratic (2831496813673291)⟩, ⟨25391,.quadratic (2831437369279297)⟩, ⟨25392,.quadratic (2831363251923011)⟩, ⟨25393,.quadratic (2831288139326623)⟩, ⟨25394,.quadratic (2831249369317270)⟩, ⟨25395,.quadratic (2831191755885705)⟩, ⟨25396,.quadratic (2831140778311812)⟩, ⟨25397,.quadratic (2831065576762787)⟩, ⟨25398,.quadratic (2831026816276163)⟩, ⟨25399,.quadratic (2830969314680710)⟩, ⟨25400,.quadratic (2830895506609616)⟩, ⟨25401,.quadratic (2830820702751448)⟩, ⟨25402,.quadratic (2830782398995795)⟩, ⟨25403,.quadratic (2830725341244042)⟩, ⟨25404,.quadratic (2830651931519149)⟩, ⟨25405,.quadratic (2830577526040016)⟩, ⟨25406,.quadratic (2830539611558699)⟩, ⟨25407,.quadratic (2830482760903241)⟩, ⟨25408,.quadratic (2830432643966105)⟩, ⟨25409,.quadratic (2830358150313247)⟩, ⟨25410,.quadratic (2830319730529624)⟩, ⟨25411,.quadratic (2830264622767514)⟩, ⟨25412,.quadratic (2830191526524970)⟩, ⟨25413,.quadratic (2830117432647682)⟩, ⟨25414,.quadratic (2830079993093013)⟩, ⟨25415,.quadratic (2830023700405928)⟩, ⟨25416,.quadratic (2829952155011989)⟩, ⟨25417,.quadratic (2829878462231364)⟩, ⟨25418,.quadratic (2829840885791461)⟩, ⟨25419,.quadratic (2829786442022206)⟩, ⟨25420,.quadratic (2829736050971062)⟩, ⟨25421,.quadratic (2829662271734084)⟩, ⟨25422,.quadratic (2829624704066544)⟩, ⟨25423,.quadratic (2829570381635079)⟩, ⟨25424,.quadratic (2829499158235404)⟩, ⟨25425,.quadratic (2829425781020643)⟩, ⟨25426,.quadratic (2829388688405837)⟩, ⟨25427,.quadratic (2829334811010133)⟩, ⟨25428,.quadratic (2829263992325715)⟩, ⟨25429,.quadratic (2829191017859465)⟩, ⟨25430,.quadratic (2829154308560322)⟩, ⟨25431,.quadratic (2829100647699880)⟩, ⟨25432,.quadratic (2829051133350250)⟩, ⟨25433,.quadratic (2828978072861871)⟩, ⟨25434,.quadratic (2828940856161498)⟩, ⟨25435,.quadratic (2828888958018943)⟩, ⟨25436,.quadratic (2828818463376980)⟩, ⟨25437,.quadratic (2828745806070699)⟩, ⟨25438,.quadratic (2828709578668989)⟩, ⟨25439,.quadratic (2828656486587478)⟩, ⟨30553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22055,.truncation 3⟩, ⟨27968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18669,.truncation 4⟩, ⟨24199,.truncation 2⟩, ⟨25383,.neighbor⟩, ⟨25439,.truncation 2⟩, ⟨31353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20978,.truncation 3⟩, ⟨22055,.neighbor⟩, ⟨27580,.truncation 1⟩, ⟨27968,.neighbor⟩, ⟨28768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18669,.truncation 4⟩, ⟨24199,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20977,.truncation 3⟩, ⟨22055,.neighbor⟩, ⟨27580,.truncation 1⟩, ⟨28768,.neighbor⟩, ⟨28821,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18669,.truncation 4⟩, ⟨24199,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20929,.truncation 3⟩, ⟨22055,.neighbor⟩, ⟨27580,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1358

private def plans : List Plan := [⟨Stage1357.overrides,Stage1357.pieces⟩, ⟨Stage1358.overrides,Stage1358.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1358 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3381 (ordinaryHeadBands% 3381,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1356 Rebate800OrdinaryScanReads1354To1356.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1356<headSlot k) (high : headSlot k≤1358) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1357 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1358 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1357=3381 by decide +kernel] at lower
  rw [show firstHeadScore 1358=3385 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3381≤k := lower.trans starts
  have beforeEnd : k<3393 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1356 1358
    Rebate800OrdinaryScanReads1354To1356.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1356To1358

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1358To1360

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1359

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18651,.truncation 4⟩, ⟨25371,.truncation 2⟩, ⟨25372,.quadratic (2832541969013089)⟩, ⟨25373,.quadratic (2832465945675573)⟩, ⟨25374,.quadratic (2832427655757573)⟩, ⟨25375,.quadratic (2832367602437699)⟩, ⟨25376,.quadratic (2832291835098128)⟩, ⟨25377,.quadratic (2832216206035082)⟩, ⟨25378,.quadratic (2832177303326707)⟩, ⟨25379,.quadratic (2832117688910101)⟩, ⟨25380,.quadratic (2832043448274152)⟩, ⟨25381,.quadratic (2831968214163095)⟩, ⟨25382,.quadratic (2831930761550021)⟩, ⟨25383,.quadratic (2831871348402820)⟩, ⟨25384,.quadratic (2831821238168889)⟩, ⟨25385,.quadratic (2831745915164327)⟩, ⟨25386,.quadratic (2831706886406065)⟩, ⟨25387,.quadratic (2831649207704869)⟩, ⟨25388,.quadratic (2831575274374589)⟩, ⟨25389,.quadratic (2831500347866138)⟩, ⟨25390,.quadratic (2831463368056565)⟩, ⟨25391,.quadratic (2831404505479457)⟩, ⟨25392,.quadratic (2831330968916911)⟩, ⟨25393,.quadratic (2831256439700614)⟩, ⟨25394,.quadratic (2831218250432790)⟩, ⟨25395,.quadratic (2831161219736327)⟩, ⟨25396,.quadratic (2831111964446651)⟩, ⟨25397,.quadratic (2831037347627502)⟩, ⟨25398,.quadratic (2831000240424270)⟩, ⟨25399,.quadratic (2830943323552577)⟩, ⟨25400,.quadratic (2830870098265386)⟩, ⟨25401,.quadratic (2830795880286277)⟩, ⟨25402,.quadratic (2830758159562580)⟩, ⟨25403,.quadratic (2830701687999954)⟩, ⟨25404,.quadratic (2830630006478469)⟩, ⟨25405,.quadratic (2830556188037277)⟩, ⟨25406,.quadratic (2830519943273516)⟩, ⟨25407,.quadratic (2830463680513183)⟩, ⟨25408,.quadratic (2830414148871166)⟩, ⟨25409,.quadratic (2830340243411902)⟩, ⟨25410,.quadratic (2830302409153152)⟩, ⟨25411,.quadratic (2830247889841416)⟩, ⟨25412,.quadratic (2830176528104800)⟩, ⟨25413,.quadratic (2830103023890231)⟩, ⟨25414,.quadratic (2830067251348169)⟩, ⟨25415,.quadratic (2830011548552131)⟩, ⟨25416,.quadratic (2829940590282977)⟩, ⟨25417,.quadratic (2829867487839553)⟩, ⟨25418,.quadratic (2829830498256815)⟩, ⟨25419,.quadratic (2829776644252894)⟩, ⟨25420,.quadratic (2829727992345232)⟩, ⟨25421,.quadratic (2829654803958682)⟩, ⟨25422,.quadratic (2829618914889955)⟩, ⟨25423,.quadratic (2829565183028899)⟩, ⟨25424,.quadratic (2829494547339488)⟩, ⟨25425,.quadratic (2829421760983560)⟩, ⟨25426,.quadratic (2829385255832364)⟩, ⟨25427,.quadratic (2829331968823760)⟩, ⟨25428,.quadratic (2829262893841210)⟩, ⟨25429,.quadratic (2829190510618601)⟩, ⟨30549,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22040,.truncation 3⟩, ⟨27960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18651,.truncation 4⟩, ⟨24187,.truncation 2⟩, ⟨25371,.neighbor⟩, ⟨25429,.truncation 2⟩, ⟨31349,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20962,.truncation 3⟩, ⟨22040,.neighbor⟩, ⟨27572,.truncation 1⟩, ⟨27960,.neighbor⟩, ⟨28760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18651,.truncation 4⟩, ⟨24187,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32149,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20962,.truncation 3⟩, ⟨22040,.neighbor⟩, ⟨27572,.truncation 1⟩, ⟨28760,.neighbor⟩, ⟨28816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18650,.truncation 4⟩, ⟨24187,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32949,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20913,.truncation 3⟩, ⟨22040,.neighbor⟩, ⟨27572,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1359

namespace Stage1360

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18634,.truncation 4⟩, ⟨25359,.truncation 2⟩, ⟨25360,.quadratic (2833222662893601)⟩, ⟨25361,.quadratic (2833146520419211)⟩, ⟨25362,.quadratic (2833107951497076)⟩, ⟨25363,.quadratic (2833047734454857)⟩, ⟨25364,.quadratic (2832971851240217)⟩, ⟨25365,.quadratic (2832896101990003)⟩, ⟨25366,.quadratic (2832858503105767)⟩, ⟨25367,.quadratic (2832797116855462)⟩, ⟨25368,.quadratic (2832722754381005)⟩, ⟨25369,.quadratic (2832647399179264)⟩, ⟨25370,.quadratic (2832609666848558)⟩, ⟨25371,.quadratic (2832550084282887)⟩, ⟨25372,.quadratic (2832500838607316)⟩, ⟨25373,.quadratic (2832425394611635)⟩, ⟨25374,.quadratic (2832387681959464)⟩, ⟨25375,.quadratic (2832328206869237)⟩, ⟨25376,.quadratic (2832254149554311)⟩, ⟨25377,.quadratic (2832179100793457)⟩, ⟨25378,.quadratic (2832141848181582)⟩, ⟨25379,.quadratic (2832082813270821)⟩, ⟨25380,.quadratic (2832009151190295)⟩, ⟨25381,.quadratic (2831934498638899)⟩, ⟨25382,.quadratic (2831897624818485)⟩, ⟨25383,.quadratic (2831838792191525)⟩, ⟨25384,.quadratic (2831790397767273)⟩, ⟨25385,.quadratic (2831715657558030)⟩, ⟨25386,.quadratic (2831678279955694)⟩, ⟨25387,.quadratic (2831621183814160)⟩, ⟨25388,.quadratic (2831547831515849)⟩, ⟨25389,.quadratic (2831473488904771)⟩, ⟨25390,.quadratic (2831437090489773)⟩, ⟨25391,.quadratic (2831378811455062)⟩, ⟨25392,.quadratic (2831306996131188)⟩, ⟨25393,.quadratic (2831233052190821)⟩, ⟨25394,.quadratic (2831196515402838)⟩, ⟨25395,.quadratic (2831140070171010)⟩, ⟨25396,.quadratic (2831091398091237)⟩, ⟨25397,.quadratic (2831017367577363)⟩, ⟨25398,.quadratic (2830980843629195)⟩, ⟨25399,.quadratic (2830924513476764)⟩, ⟨25400,.quadratic (2830853015617368)⟩, ⟨25401,.quadratic (2830779385279369)⟩, ⟨25402,.quadratic (2830743333848721)⟩, ⟨25403,.quadratic (2830687450870254)⟩, ⟨25404,.quadratic (2830616355053814)⟩, ⟨25405,.quadratic (2830543125597511)⟩, ⟨25406,.quadratic (2830507466496391)⟩, ⟨25407,.quadratic (2830451792305818)⟩, ⟨25408,.quadratic (2830403993520259)⟩, ⟨25409,.quadratic (2830330677796257)⟩, ⟨25410,.quadratic (2830294508983890)⟩, ⟨25411,.quadratic (2830240579272937)⟩, ⟨25412,.quadratic (2830169804356720)⟩, ⟨25413,.quadratic (2830096890184174)⟩, ⟨25414,.quadratic (2830061704220499)⟩, ⟨25415,.quadratic (2830006590893519)⟩, ⟨25416,.quadratic (2829937369965389)⟩, ⟨25417,.quadratic (2829864857859110)⟩, ⟨25418,.quadratic (2829829545000655)⟩, ⟨25419,.quadratic (2829776281382504)⟩, ⟨30545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22028,.truncation 3⟩, ⟨27952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18634,.truncation 4⟩, ⟨24175,.truncation 2⟩, ⟨25359,.neighbor⟩, ⟨25420,.truncation 2⟩, ⟨31345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20951,.truncation 3⟩, ⟨22028,.neighbor⟩, ⟨27564,.truncation 1⟩, ⟨27952,.neighbor⟩, ⟨28752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18633,.truncation 4⟩, ⟨24175,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20946,.truncation 3⟩, ⟨22028,.neighbor⟩, ⟨27564,.truncation 1⟩, ⟨28752,.neighbor⟩, ⟨28810,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18632,.truncation 4⟩, ⟨24175,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20897,.truncation 3⟩, ⟨22028,.neighbor⟩, ⟨27564,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1360

private def plans : List Plan := [⟨Stage1359.overrides,Stage1359.pieces⟩, ⟨Stage1360.overrides,Stage1360.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1360 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3389 (ordinaryHeadBands% 3389,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1358 Rebate800OrdinaryScanReads1356To1358.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1358<headSlot k) (high : headSlot k≤1360) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1359 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1360 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1359=3389 by decide +kernel] at lower
  rw [show firstHeadScore 1360=3393 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3389≤k := lower.trans starts
  have beforeEnd : k<3401 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1358 1360
    Rebate800OrdinaryScanReads1356To1358.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1358To1360

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1360To1362

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1361

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18617,.truncation 4⟩, ⟨25347,.truncation 2⟩, ⟨25348,.quadratic (2833902511350277)⟩, ⟨25349,.quadratic (2833826250049303)⟩, ⟨25350,.quadratic (2833788968685258)⟩, ⟨25351,.quadratic (2833726992952192)⟩, ⟨25352,.quadratic (2833650994172826)⟩, ⟨25353,.quadratic (2833575124354188)⟩, ⟨25354,.quadratic (2833537247412394)⟩, ⟨25355,.quadratic (2833475692332929)⟩, ⟨25356,.quadratic (2833401208213211)⟩, ⟨25357,.quadratic (2833325730828476)⟩, ⟨25358,.quadratic (2833289282945413)⟩, ⟨25359,.quadratic (2833227931711638)⟩, ⟨25360,.quadratic (2833179547865105)⟩, ⟨25361,.quadratic (2833103983378405)⟩, ⟨25362,.quadratic (2833065990216308)⟩, ⟨25363,.quadratic (2833006349713327)⟩, ⟨25364,.quadratic (2832932170417175)⟩, ⟨25365,.quadratic (2832856999872773)⟩, ⟨25366,.quadratic (2832821045065003)⟩, ⟨25367,.quadratic (2832760236813406)⟩, ⟨25368,.quadratic (2832686450833900)⟩, ⟨25369,.quadratic (2832611675152194)⟩, ⟨25370,.quadratic (2832574520068560)⟩, ⟨25371,.quadratic (2832515515757453)⟩, ⟨25372,.quadratic (2832467979222337)⟩, ⟨25373,.quadratic (2832393116012713)⟩, ⟨25374,.quadratic (2832357052353026)⟩, ⟨25375,.quadratic (2832298157293967)⟩, ⟨25376,.quadratic (2832224679075946)⟩, ⟨25377,.quadratic (2832150212456214)⟩, ⟨25378,.quadratic (2832113538894732)⟩, ⟨25379,.quadratic (2832055085245872)⟩, ⟨25380,.quadratic (2831983137874110)⟩, ⟨25381,.quadratic (2831909068633977)⟩, ⟨25382,.quadratic (2831873845358831)⟩, ⟨25383,.quadratic (2831815596096425)⟩, ⟨25384,.quadratic (2831767783003804)⟩, ⟨25385,.quadratic (2831693627236884)⟩, ⟨25386,.quadratic (2831656831488214)⟩, ⟨25387,.quadratic (2831600319628678)⟩, ⟨25388,.quadratic (2831528687651478)⟩, ⟨25389,.quadratic (2831454930741367)⟩, ⟨25390,.quadratic (2831420183767628)⟩, ⟨25391,.quadratic (2831362490726451)⟩, ⟨25392,.quadratic (2831291259185824)⟩, ⟨25393,.quadratic (2831217902152672)⟩, ⟨25394,.quadratic (2831181949474678)⟩, ⟨25395,.quadratic (2831126091650199)⟩, ⟨25396,.quadratic (2831079146060144)⟩, ⟨25397,.quadratic (2831005703976633)⟩, ⟨25398,.quadratic (2830970848180269)⟩, ⟨25399,.quadratic (2830915106729756)⟩, ⟨25400,.quadratic (2830844194281090)⟩, ⟨25401,.quadratic (2830771152999967)⟩, ⟨25402,.quadratic (2830735686941763)⟩, ⟨25403,.quadratic (2830680392244280)⟩, ⟨25404,.quadratic (2830611027629681)⟩, ⟨25405,.quadratic (2830538387614128)⟩, ⟨25406,.quadratic (2830504392409116)⟩, ⟨25407,.quadratic (2830449307523073)⟩, ⟨25408,.quadratic (2830402095115163)⟩, ⟨25409,.quadratic (2830329368921069)⟩, ⟨25410,.quadratic (2830293786101611)⟩, ⟨25411,.quadratic (2830240445676088)⟩, ⟨30541,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22014,.truncation 3⟩, ⟨27944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18617,.truncation 4⟩, ⟨24163,.truncation 2⟩, ⟨25347,.neighbor⟩, ⟨25411,.truncation 2⟩, ⟨31341,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20933,.truncation 3⟩, ⟨20934,.neighbor⟩, ⟨20937,.truncation 3⟩, ⟨20939,.neighbor⟩, ⟨20943,.truncation 3⟩, ⟨22014,.neighbor⟩, ⟨27556,.truncation 1⟩, ⟨27944,.neighbor⟩, ⟨28744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18616,.truncation 4⟩, ⟨24163,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32141,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20930,.truncation 3⟩, ⟨22014,.neighbor⟩, ⟨27556,.truncation 1⟩, ⟨28744,.neighbor⟩, ⟨28804,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18616,.truncation 4⟩, ⟨24163,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32941,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20881,.truncation 3⟩, ⟨22014,.neighbor⟩, ⟨27556,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1361

namespace Stage1362

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18599,.truncation 4⟩, ⟨25335,.truncation 2⟩, ⟨25336,.quadratic (2834581463252004)⟩, ⟨25337,.quadratic (2834505084298014)⟩, ⟨25338,.quadratic (2834467521548790)⟩, ⟨25339,.quadratic (2834405387994235)⟩, ⟨25340,.quadratic (2834329275611514)⟩, ⟨25341,.quadratic (2834253287053376)⟩, ⟨25342,.quadratic (2834216686206569)⟩, ⟨25343,.quadratic (2834153390904942)⟩, ⟨25344,.quadratic (2834078786236076)⟩, ⟨25345,.quadratic (2834003189342716)⟩, ⟨25346,.quadratic (2833966456402604)⟩, ⟨25347,.quadratic (2833904947013050)⟩, ⟨25348,.quadratic (2833857419964583)⟩, ⟨25349,.quadratic (2833781735225070)⟩, ⟨25350,.quadratic (2833745028598241)⟩, ⟨25351,.quadratic (2833683628187640)⟩, ⟨25352,.quadratic (2833609326933611)⟩, ⟨25353,.quadratic (2833534034301605)⟩, ⟨25354,.quadratic (2833497796130618)⟩, ⟨25355,.quadratic (2833436817518870)⟩, ⟨25356,.quadratic (2833362908378686)⟩, ⟨25357,.quadratic (2833288008924326)⟩, ⟨25358,.quadratic (2833252136634588)⟩, ⟨25359,.quadratic (2833191362087555)⟩, ⟨25360,.quadratic (2833144680888715)⟩, ⟨25361,.quadratic (2833069695285586)⟩, ⟨25362,.quadratic (2833033344924674)⟩, ⟨25363,.quadratic (2832974282444714)⟩, ⟨25364,.quadratic (2832900680093589)⟩, ⟨25365,.quadratic (2832826089552197)⟩, ⟨25366,.quadratic (2832790712150779)⟩, ⟨25367,.quadratic (2832730482678773)⟩, ⟨25368,.quadratic (2832658405048135)⟩, ⟨25369,.quadratic (2832584210732636)⟩, ⟨25370,.quadratic (2832548703638008)⟩, ⟨25371,.quadratic (2832490280097664)⟩, ⟨25372,.quadratic (2832443322896776)⟩, ⟨25373,.quadratic (2832369042342969)⟩, ⟨25374,.quadratic (2832333558384420)⟩, ⟨25375,.quadratic (2832275245391078)⟩, ⟨25376,.quadratic (2832203480845530)⟩, ⟨25377,.quadratic (2832129598080625)⟩, ⟨25378,.quadratic (2832094574262791)⟩, ⟨25379,.quadratic (2832036704715639)⟩, ⟨25380,.quadratic (2831965339099585)⟩, ⟨25381,.quadratic (2831891854725912)⟩, ⟨25382,.quadratic (2831857213526378)⟩, ⟨25383,.quadratic (2831799549074177)⟩, ⟨25384,.quadratic (2831753455535353)⟩, ⟨25385,.quadratic (2831679886069969)⟩, ⟨25386,.quadratic (2831644741357501)⟩, ⟨25387,.quadratic (2831588816178112)⟩, ⟨25388,.quadratic (2831517768392021)⟩, ⟨25389,.quadratic (2831444599176561)⟩, ⟨25390,.quadratic (2831410436448809)⟩, ⟨25391,.quadratic (2831353330932659)⟩, ⟨25392,.quadratic (2831283824244154)⟩, ⟨25393,.quadratic (2831211055712656)⟩, ⟨25394,.quadratic (2831176769622070)⟩, ⟨25395,.quadratic (2831121500210505)⟩, ⟨25396,.quadratic (2831075139728988)⟩, ⟨25397,.quadratic (2831002286408596)⟩, ⟨25398,.quadratic (2830968015707029)⟩, ⟨25399,.quadratic (2830912862242630)⟩, ⟨25400,.quadratic (2830843679205934)⟩, ⟨30537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨22000,.truncation 3⟩, ⟨27936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18599,.truncation 4⟩, ⟨24151,.truncation 2⟩, ⟨25335,.neighbor⟩, ⟨25401,.truncation 2⟩, ⟨31337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20928,.truncation 3⟩, ⟨22000,.neighbor⟩, ⟨27548,.truncation 1⟩, ⟨27936,.neighbor⟩, ⟨28736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18598,.truncation 4⟩, ⟨24151,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20914,.truncation 3⟩, ⟨22000,.neighbor⟩, ⟨27548,.truncation 1⟩, ⟨28736,.neighbor⟩, ⟨28800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18597,.truncation 4⟩, ⟨24151,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20865,.truncation 3⟩, ⟨22000,.neighbor⟩, ⟨27548,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1362

private def plans : List Plan := [⟨Stage1361.overrides,Stage1361.pieces⟩, ⟨Stage1362.overrides,Stage1362.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1362 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3397 (ordinaryHeadBands% 3397,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1360 Rebate800OrdinaryScanReads1358To1360.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1360<headSlot k) (high : headSlot k≤1362) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1361 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1362 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1361=3397 by decide +kernel] at lower
  rw [show firstHeadScore 1362=3401 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3397≤k := lower.trans starts
  have beforeEnd : k<3409 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1360 1362
    Rebate800OrdinaryScanReads1358To1360.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1360To1362

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1362To1364

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1363

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18581,.truncation 4⟩, ⟨25323,.truncation 2⟩, ⟨25324,.quadratic (2835259543181244)⟩, ⟨25325,.quadratic (2835183047022797)⟩, ⟨25326,.quadratic (2835146764683362)⟩, ⟨25327,.quadratic (2835082894819682)⟩, ⟨25328,.quadratic (2835006669520648)⟩, ⟨25329,.quadratic (2834930562110429)⟩, ⟨25330,.quadratic (2834893687223489)⟩, ⟨25331,.quadratic (2834830235343004)⟩, ⟨25332,.quadratic (2834755510936143)⟩, ⟨25333,.quadratic (2834679793660391)⟩, ⟨25334,.quadratic (2834644330781697)⟩, ⟨25335,.quadratic (2834581080317404)⟩, ⟨25336,.quadratic (2834534402348049)⟩, ⟨25337,.quadratic (2834458598905387)⟩, ⟨25338,.quadratic (2834421609843206)⟩, ⟨25339,.quadratic (2834360049946580)⟩, ⟨25340,.quadratic (2834285628644328)⟩, ⟨25341,.quadratic (2834210216389683)⟩, ⟨25342,.quadratic (2834175250617344)⟩, ⟨25343,.quadratic (2834112530046859)⟩, ⟨25344,.quadratic (2834038499051795)⟩, ⟨25345,.quadratic (2833963478536832)⟩, ⟨25346,.quadratic (2833927320011046)⟩, ⟨25347,.quadratic (2833866385885487)⟩, ⟨25348,.quadratic (2833820554954395)⟩, ⟨25349,.quadratic (2833745447344592)⟩, ⟨25350,.quadratic (2833710378071602)⟩, ⟨25351,.quadratic (2833649554275101)⟩, ⟨25352,.quadratic (2833575828057855)⟩, ⟨25353,.quadratic (2833501113533714)⟩, ⟨25354,.quadratic (2833465450937860)⟩, ⟨25355,.quadratic (2833405049037839)⟩, ⟨25356,.quadratic (2833332841669636)⟩, ⟨25357,.quadratic (2833258521580767)⟩, ⟨25358,.quadratic (2833224290997502)⟩, ⟨25359,.quadratic (2833164094997025)⟩, ⟨25360,.quadratic (2833117991282255)⟩, ⟨25361,.quadratic (2833043586260993)⟩, ⟨25362,.quadratic (2833007813563009)⟩, ⟨25363,.quadratic (2832949330601077)⟩, ⟨25364,.quadratic (2832877435506932)⟩, ⟨25365,.quadratic (2832803426845341)⟩, ⟨25366,.quadratic (2832769696824686)⟩, ⟨25367,.quadratic (2832710048925244)⟩, ⟨25368,.quadratic (2832638550927669)⟩, ⟨25369,.quadratic (2832564939810251)⟩, ⟨25370,.quadratic (2832530012873591)⟩, ⟨25371,.quadratic (2832472172134997)⟩, ⟨25372,.quadratic (2832426927697454)⟩, ⟨25373,.quadratic (2832353231421424)⟩, ⟨25374,.quadratic (2832319396171586)⟩, ⟨25375,.quadratic (2832261667806292)⟩, ⟨25376,.quadratic (2832190485587361)⟩, ⟨25377,.quadratic (2832117188288390)⟩, ⟨25378,.quadratic (2832082747397417)⟩, ⟨25379,.quadratic (2832025463346152)⟩, ⟨25380,.quadratic (2831955816354415)⟩, ⟨25381,.quadratic (2831882919067754)⟩, ⟨25382,.quadratic (2831849927784226)⟩, ⟨25383,.quadratic (2831792850129245)⟩, ⟨25384,.quadratic (2831747340488247)⟩, ⟨25385,.quadratic (2831674358788327)⟩, ⟨25386,.quadratic (2831639798033477)⟩, ⟨25387,.quadratic (2831584460091426)⟩, ⟨25388,.quadratic (2831515135515605)⟩, ⟨25389,.quadratic (2831442554508651)⟩, ⟨25390,.quadratic (2831410056819069)⟩, ⟨30533,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21987,.truncation 3⟩, ⟨27928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18581,.truncation 4⟩, ⟨24139,.truncation 2⟩, ⟨25323,.neighbor⟩, ⟨25391,.truncation 2⟩, ⟨31333,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20912,.truncation 3⟩, ⟨21987,.neighbor⟩, ⟨27540,.truncation 1⟩, ⟨27928,.neighbor⟩, ⟨28728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18580,.truncation 4⟩, ⟨24139,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32133,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20899,.truncation 3⟩, ⟨20904,.neighbor⟩, ⟨20905,.truncation 3⟩, ⟨21987,.neighbor⟩, ⟨27540,.truncation 1⟩, ⟨28728,.neighbor⟩, ⟨28794,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18579,.truncation 4⟩, ⟨24139,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32933,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20849,.truncation 3⟩, ⟨21987,.neighbor⟩, ⟨27540,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1363

namespace Stage1364

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18565,.truncation 4⟩, ⟨25311,.truncation 2⟩, ⟨25312,.quadratic (2835936731722357)⟩, ⟨25313,.quadratic (2835860120584829)⟩, ⟨25314,.quadratic (2835823556553519)⟩, ⟨25315,.quadratic (2835759534382197)⟩, ⟨25316,.quadratic (2835683197684048)⟩, ⟨25317,.quadratic (2835606973285353)⟩, ⟨25318,.quadratic (2835571366156715)⟩, ⟨25319,.quadratic (2835506188848354)⟩, ⟨25320,.quadratic (2835431346525534)⟩, ⟨25321,.quadratic (2835355510122539)⟩, ⟨25322,.quadratic (2835319765836986)⟩, ⟨25323,.quadratic (2835256360701530)⟩, ⟨25324,.quadratic (2835210530180668)⟩, ⟨25325,.quadratic (2835134607277126)⟩, ⟨25326,.quadratic (2835098897021403)⟩, ⟨25327,.quadratic (2835035599411581)⟩, ⟨25328,.quadratic (2834961058437687)⟩, ⟨25329,.quadratic (2834885525808532)⟩, ⟨25330,.quadratic (2834850273234658)⟩, ⟨25331,.quadratic (2834787395142734)⟩, ⟨25332,.quadratic (2834713242893592)⟩, ⟨25333,.quadratic (2834638101314946)⟩, ⟨25334,.quadratic (2834603211878117)⟩, ⟨25335,.quadratic (2834540534960977)⟩, ⟨25336,.quadratic (2834495546665239)⟩, ⟨25337,.quadratic (2834420319342876)⟩, ⟨25338,.quadratic (2834384963787030)⟩, ⟨25339,.quadratic (2834323978563345)⟩, ⟨25340,.quadratic (2834250130847837)⟩, ⟨25341,.quadratic (2834175294915072)⟩, ⟨25342,.quadratic (2834140903391182)⟩, ⟨25343,.quadratic (2834078758231285)⟩, ⟨25344,.quadratic (2834006422093257)⟩, ⟨25345,.quadratic (2833931978885255)⟩, ⟨25346,.quadratic (2833897456447474)⟩, ⟨25347,.quadratic (2833837098960215)⟩, ⟨25348,.quadratic (2833791843514372)⟩, ⟨25349,.quadratic (2833717314493466)⟩, ⟨25350,.quadratic (2833682820954617)⟩, ⟨25351,.quadratic (2833622574393162)⟩, ⟨25352,.quadratic (2833550549163772)⟩, ⟨25353,.quadratic (2833476414582521)⟩, ⟨25354,.quadratic (2833442392698402)⟩, ⟨25355,.quadratic (2833382570081028)⟩, ⟨25356,.quadratic (2833310940433230)⟩, ⟨25357,.quadratic (2833237201438737)⟩, ⟨25358,.quadratic (2833203549166509)⟩, ⟨25359,.quadratic (2833143933484748)⟩, ⟨25360,.quadratic (2833099535999742)⟩, ⟨25361,.quadratic (2833025713399395)⟩, ⟨25362,.quadratic (2832991587282990)⟩, ⟨25363,.quadratic (2832933686627598)⟩, ⟨25364,.quadratic (2832862371588981)⟩, ⟨25365,.quadratic (2832788946547325)⟩, ⟨25366,.quadratic (2832755796906044)⟩, ⟨25367,.quadratic (2832696732334152)⟩, ⟨25368,.quadratic (2832626946340499)⟩, ⟨25369,.quadratic (2832553920098956)⟩, ⟨25370,.quadratic (2832520641467067)⟩, ⟨25371,.quadratic (2832463386040107)⟩, ⟨25372,.quadratic (2832418724334939)⟩, ⟨25373,.quadratic (2832345614308636)⟩, ⟨25374,.quadratic (2832312362119635)⟩, ⟨25375,.quadratic (2832255219367241)⟩, ⟨25376,.quadratic (2832185754146677)⟩, ⟨25377,.quadratic (2832113044004905)⟩, ⟨25378,.quadratic (2832080251490116)⟩, ⟨25379,.quadratic (2832023553949167)⟩, ⟨25380,.quadratic (2831954490555014)⟩, ⟨25381,.quadratic (2831882180741490)⟩, ⟨25382,.quadratic (2831849773138985)⟩, ⟨30529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21974,.truncation 3⟩, ⟨27920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18564,.truncation 4⟩, ⟨24127,.truncation 2⟩, ⟨25311,.neighbor⟩, ⟨25382,.truncation 2⟩, ⟨31329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20896,.truncation 3⟩, ⟨21974,.neighbor⟩, ⟨27532,.truncation 1⟩, ⟨27920,.neighbor⟩, ⟨28720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18563,.truncation 4⟩, ⟨24127,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20884,.truncation 3⟩, ⟨20885,.neighbor⟩, ⟨20886,.truncation 3⟩, ⟨20888,.neighbor⟩, ⟨20889,.truncation 3⟩, ⟨20890,.neighbor⟩, ⟨20892,.truncation 3⟩, ⟨20893,.neighbor⟩, ⟨20894,.truncation 3⟩, ⟨21974,.neighbor⟩, ⟨27532,.truncation 1⟩, ⟨28720,.neighbor⟩, ⟨28787,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18563,.truncation 4⟩, ⟨24127,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20833,.truncation 3⟩, ⟨21974,.neighbor⟩, ⟨27532,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1364

private def plans : List Plan := [⟨Stage1363.overrides,Stage1363.pieces⟩, ⟨Stage1364.overrides,Stage1364.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1364 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3405 (ordinaryHeadBands% 3405,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1362 Rebate800OrdinaryScanReads1360To1362.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1362<headSlot k) (high : headSlot k≤1364) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1363 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1364 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1363=3405 by decide +kernel] at lower
  rw [show firstHeadScore 1364=3409 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3405≤k := lower.trans starts
  have beforeEnd : k<3417 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1362 1364
    Rebate800OrdinaryScanReads1360To1362.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1362To1364

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1364To1366

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1365

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18546,.truncation 4⟩, ⟨25299,.truncation 2⟩, ⟨25300,.quadratic (2836613045581104)⟩, ⟨25301,.quadratic (2836536321099122)⟩, ⟨25302,.quadratic (2836501016992328)⟩, ⟨25303,.quadratic (2836435286327307)⟩, ⟨25304,.quadratic (2836358840045953)⟩, ⟨25305,.quadratic (2836282500556657)⟩, ⟨25306,.quadratic (2836246609653281)⟩, ⟨25307,.quadratic (2836181285299308)⟩, ⟨25308,.quadratic (2836106326853462)⟩, ⟨25309,.quadratic (2836030373564772)⟩, ⟨25310,.quadratic (2835995882577936)⟩, ⟨25311,.quadratic (2835930759966879)⟩, ⟨25312,.quadratic (2835885771741878)⟩, ⟨25313,.quadratic (2835809731488961)⟩, ⟨25314,.quadratic (2835773737130345)⟩, ⟨25315,.quadratic (2835710285762951)⟩, ⟨25316,.quadratic (2835635626673172)⟩, ⟨25317,.quadratic (2835559974950320)⟩, ⟨25318,.quadratic (2835525989480690)⟩, ⟨25319,.quadratic (2835461384474308)⟩, ⟨25320,.quadratic (2835387113194307)⟩, ⟨25321,.quadratic (2835311850790126)⟩, ⟨25322,.quadratic (2835276679133592)⟩, ⟨25323,.quadratic (2835213846500243)⟩, ⟨25324,.quadratic (2835169699080909)⟩, ⟨25325,.quadratic (2835094351143678)⟩, ⟨25326,.quadratic (2835060261725411)⟩, ⟨25327,.quadratic (2834997537792422)⟩, ⟨25328,.quadratic (2834923568882800)⟩, ⟨25329,.quadratic (2834848611767837)⟩, ⟨25330,.quadratic (2834813932314522)⟩, ⟨25331,.quadratic (2834751627712510)⟩, ⟨25332,.quadratic (2834679163740316)⟩, ⟨25333,.quadratic (2834604598225209)⟩, ⟨25334,.quadratic (2834571340886116)⟩, ⟨25335,.quadratic (2834509238788006)⟩, ⟨25336,.quadratic (2834464824136078)⟩, ⟨25337,.quadratic (2834390173312618)⟩, ⟨25338,.quadratic (2834355391987215)⟩, ⟨25339,.quadratic (2834294982198865)⟩, ⟨25340,.quadratic (2834222828473616)⟩, ⟨25341,.quadratic (2834148570327992)⟩, ⟨25342,.quadratic (2834115813805983)⟩, ⟨25343,.quadratic (2834054245806038)⟩, ⟨25344,.quadratic (2833982485689711)⟩, ⟨25345,.quadratic (2833908621646718)⟩, ⟨25346,.quadratic (2833874675198847)⟩, ⟨25347,.quadratic (2833814895681654)⟩, ⟨25348,.quadratic (2833771340140658)⟩, ⟨25349,.quadratic (2833697391573904)⟩, ⟨25350,.quadratic (2833664538145783)⟩, ⟨25351,.quadratic (2833604871665364)⟩, ⟨25352,.quadratic (2833533424454301)⟩, ⟨25353,.quadratic (2833459871507406)⟩, ⟨25354,.quadratic (2833426428388561)⟩, ⟨25355,.quadratic (2833367186822723)⟩, ⟨25356,.quadratic (2833297262503821)⟩, ⟨25357,.quadratic (2833224106351144)⟩, ⟨25358,.quadratic (2833192099629694)⟩, ⟨25359,.quadratic (2833133066778790)⟩, ⟨25360,.quadratic (2833089249918100)⟩, ⟨25361,.quadratic (2833016011534493)⟩, ⟨25362,.quadratic (2832982466645671)⟩, ⟨25363,.quadratic (2832925150000636)⟩, ⟨25364,.quadratic (2832855546044652)⟩, ⟨25365,.quadratic (2832782706660702)⟩, ⟨25366,.quadratic (2832751204206748)⟩, ⟨25367,.quadratic (2832692725062268)⟩, ⟨25368,.quadratic (2832623521508674)⟩, ⟨25369,.quadratic (2832551081586696)⟩, ⟨25370,.quadratic (2832518385728828)⟩, ⟨25371,.quadratic (2832461715629183)⟩, ⟨30525,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21960,.truncation 3⟩, ⟨27912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18546,.truncation 4⟩, ⟨24115,.truncation 2⟩, ⟨25299,.neighbor⟩, ⟨25372,.truncation 2⟩, ⟨31325,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20881,.truncation 3⟩, ⟨21960,.neighbor⟩, ⟨27524,.truncation 1⟩, ⟨27912,.neighbor⟩, ⟨28712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18545,.truncation 4⟩, ⟨24115,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32125,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20874,.truncation 3⟩, ⟨20875,.neighbor⟩, ⟨20878,.truncation 3⟩, ⟨20879,.neighbor⟩, ⟨20880,.truncation 3⟩, ⟨21960,.neighbor⟩, ⟨27524,.truncation 1⟩, ⟨28712,.neighbor⟩, ⟨28783,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18545,.truncation 4⟩, ⟨24115,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32925,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20818,.truncation 3⟩, ⟨21960,.neighbor⟩, ⟨27524,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1365

namespace Stage1366

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18528,.truncation 4⟩, ⟨25287,.truncation 2⟩, ⟨25288,.quadratic (2837288472852707)⟩, ⟨25289,.quadratic (2837211635208033)⟩, ⟨25290,.quadratic (2837176046492712)⟩, ⟨25291,.quadratic (2837110158400738)⟩, ⟨25292,.quadratic (2837033602554486)⟩, ⟨25293,.quadratic (2836957148568784)⟩, ⟨25294,.quadratic (2836922512568995)⟩, ⟨25295,.quadratic (2836855496982035)⟩, ⟨25296,.quadratic (2836780422583052)⟩, ⟨25297,.quadratic (2836704353354752)⟩, ⟨25298,.quadratic (2836669572788686)⟩, ⟨25299,.quadratic (2836604302110147)⟩, ⟨25300,.quadratic (2836560153767029)⟩, ⟨25301,.quadratic (2836483997983087)⟩, ⟨25302,.quadratic (2836449261577369)⟩, ⟨25303,.quadratic (2836384099462065)⟩, ⟨25304,.quadratic (2836309324017725)⟩, ⟨25305,.quadratic (2836233554760123)⟩, ⟨25306,.quadratic (2836199275167802)⟩, ⟨25307,.quadratic (2836134521430717)⟩, ⟨25308,.quadratic (2836060132292752)⟩, ⟨25309,.quadratic (2835984750880317)⟩, ⟨25310,.quadratic (2835950830651866)⟩, ⟨25311,.quadratic (2835886279261774)⟩, ⟨25312,.quadratic (2835842967579533)⟩, ⟨25313,.quadratic (2835767500744351)⟩, ⟨25314,.quadratic (2835733127357887)⟩, ⟨25315,.quadratic (2835670248539411)⟩, ⟨25316,.quadratic (2835596160573795)⟩, ⟨25317,.quadratic (2835521083034537)⟩, ⟨25318,.quadratic (2835487669949275)⟩, ⟨25319,.quadratic (2835423637333986)⟩, ⟨25320,.quadratic (2835351047759750)⟩, ⟨25321,.quadratic (2835276360139390)⟩, ⟨25322,.quadratic (2835242807771846)⟩, ⟨25323,.quadratic (2835180548757512)⟩, ⟨25324,.quadratic (2835136973316268)⟩, ⟨25325,.quadratic (2835062200836638)⟩, ⟨25326,.quadratic (2835028684373830)⟩, ⟨25327,.quadratic (2834966534077035)⟩, ⟨25328,.quadratic (2834894252194482)⟩, ⟨25329,.quadratic (2834819871319213)⟩, ⟨25330,.quadratic (2834786822705495)⟩, ⟨25331,.quadratic (2834725092947091)⟩, ⟨25332,.quadratic (2834653203065501)⟩, ⟨25333,.quadratic (2834579214528637)⟩, ⟨25334,.quadratic (2834546531578349)⟩, ⟨25335,.quadratic (2834485005436892)⟩, ⟨25336,.quadratic (2834442283999024)⟩, ⟨25337,.quadratic (2834368211537568)⟩, ⟨25338,.quadratic (2834335064227335)⟩, ⟨25339,.quadratic (2834275232331443)⟩, ⟨25340,.quadratic (2834203654863079)⟩, ⟨25341,.quadratic (2834129976392644)⟩, ⟨25342,.quadratic (2834097796506379)⟩, ⟨25343,.quadratic (2834036807273859)⟩, ⟨25344,.quadratic (2833966746044087)⟩, ⟨25345,.quadratic (2833893462993928)⟩, ⟨25346,.quadratic (2833861155864853)⟩, ⟨25347,.quadratic (2833801957159174)⟩, ⟨25348,.quadratic (2833758980057280)⟩, ⟨25349,.quadratic (2833685613544849)⟩, ⟨25350,.quadratic (2833653339102529)⟩, ⟨25351,.quadratic (2833594254197378)⟩, ⟨25352,.quadratic (2833524511563512)⟩, ⟨25353,.quadratic (2833451542054097)⟩, ⟨25354,.quadratic (2833419744083716)⟩, ⟨25355,.quadratic (2833361086029827)⟩, ⟨25356,.quadratic (2833291742739206)⟩, ⟨25357,.quadratic (2833219171583230)⟩, ⟨25358,.quadratic (2833187746221947)⟩, ⟨25359,.quadratic (2833129297497260)⟩, ⟨25360,.quadratic (2833087190104473)⟩, ⟨25361,.quadratic (2833014537447775)⟩, ⟨30521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21946,.truncation 3⟩, ⟨27904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18528,.truncation 4⟩, ⟨24103,.truncation 2⟩, ⟨25287,.neighbor⟩, ⟨25362,.truncation 2⟩, ⟨31321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20865,.truncation 3⟩, ⟨21946,.neighbor⟩, ⟨27516,.truncation 1⟩, ⟨27904,.neighbor⟩, ⟨28704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18527,.truncation 4⟩, ⟨24103,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20864,.truncation 3⟩, ⟨21946,.neighbor⟩, ⟨27516,.truncation 1⟩, ⟨28704,.neighbor⟩, ⟨28777,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18527,.truncation 4⟩, ⟨24103,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20801,.truncation 3⟩, ⟨21946,.neighbor⟩, ⟨27516,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1366

private def plans : List Plan := [⟨Stage1365.overrides,Stage1365.pieces⟩, ⟨Stage1366.overrides,Stage1366.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1366 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3413 (ordinaryHeadBands% 3413,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1364 Rebate800OrdinaryScanReads1362To1364.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1364<headSlot k) (high : headSlot k≤1366) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1365 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1366 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1365=3413 by decide +kernel] at lower
  rw [show firstHeadScore 1366=3417 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3413≤k := lower.trans starts
  have beforeEnd : k<3425 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1364 1366
    Rebate800OrdinaryScanReads1362To1364.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1364To1366

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1366To1368

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1367

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18512,.truncation 4⟩, ⟨25275,.truncation 2⟩, ⟨25276,.quadratic (2837963038553504)⟩, ⟨25277,.quadratic (2837886089703932)⟩, ⟨25278,.quadratic (2837851742714679)⟩, ⟨25279,.quadratic (2837784175380261)⟩, ⟨25280,.quadratic (2837707511403595)⟩, ⟨25281,.quadratic (2837630944352127)⟩, ⟨25282,.quadratic (2837596017185653)⟩, ⟨25283,.quadratic (2837528845764657)⟩, ⟨25284,.quadratic (2837453657182722)⟩, ⟨25285,.quadratic (2837377473174648)⟩, ⟨25286,.quadratic (2837343934939822)⟩, ⟨25287,.quadratic (2837276970379981)⟩, ⟨25288,.quadratic (2837233657537111)⟩, ⟨25289,.quadratic (2837157386976324)⟩, ⟨25290,.quadratic (2837122364224456)⟩, ⟨25291,.quadratic (2837057042643021)⟩, ⟨25292,.quadratic (2836982150643658)⟩, ⟨25293,.quadratic (2836906264919505)⟩, ⟨25294,.quadratic (2836873236108371)⟩, ⟨25295,.quadratic (2836806788808460)⟩, ⟨25296,.quadratic (2836732281701633)⟩, ⟨25297,.quadratic (2836656781863103)⟩, ⟨25298,.quadratic (2836622569738688)⟩, ⟨25299,.quadratic (2836557868555833)⟩, ⟨25300,.quadratic (2836515390387627)⟩, ⟨25301,.quadratic (2836439805824740)⟩, ⟨25302,.quadratic (2836406680593534)⟩, ⟨25303,.quadratic (2836342089510345)⟩, ⟨25304,.quadratic (2836267883605379)⟩, ⟨25305,.quadratic (2836192686964173)⟩, ⟨25306,.quadratic (2836158978672272)⟩, ⟨25307,.quadratic (2836094796403110)⟩, ⟨25308,.quadratic (2836022082594535)⟩, ⟨25309,.quadratic (2835947274783916)⟩, ⟨25310,.quadratic (2835914974055747)⟩, ⟨25311,.quadratic (2835850995102713)⟩, ⟨25312,.quadratic (2835808254451067)⟩, ⟨25313,.quadratic (2835733361617478)⟩, ⟨25314,.quadratic (2835699560295377)⟩, ⟨25315,.quadratic (2835637253811256)⟩, ⟨25316,.quadratic (2835564846166118)⟩, ⟨25317,.quadratic (2835490343354406)⟩, ⟨25318,.quadratic (2835458548168347)⟩, ⟨25319,.quadratic (2835395089317013)⟩, ⟨25320,.quadratic (2835323071778009)⟩, ⟨25321,.quadratic (2835248959790948)⟩, ⟨25322,.quadratic (2835215980360986)⟩, ⟨25323,.quadratic (2835154295007949)⟩, ⟨25324,.quadratic (2835112405735945)⟩, ⟨25325,.quadratic (2835038209973874)⟩, ⟨25326,.quadratic (2835006323271381)⟩, ⟨25327,.quadratic (2834944748338462)⟩, ⟨25328,.quadratic (2834873041080325)⟩, ⟨25329,.quadratic (2834799237756925)⟩, ⟨25330,.quadratic (2834766763786604)⟩, ⟨25331,.quadratic (2834705610716175)⟩, ⟨25332,.quadratic (2834635412974968)⟩, ⟨25333,.quadratic (2834562003309243)⟩, ⟨25334,.quadratic (2834530953779657)⟩, ⟨25335,.quadratic (2834470006325550)⟩, ⟨25336,.quadratic (2834427861441417)⟩, ⟨25337,.quadratic (2834354369192702)⟩, ⟨25338,.quadratic (2834321798970220)⟩, ⟨25339,.quadratic (2834262546571160)⟩, ⟨25340,.quadratic (2834192667096602)⟩, ⟨25341,.quadratic (2834119570037869)⟩, ⟨25342,.quadratic (2834089028448524)⟩, ⟨25343,.quadratic (2834028620549482)⟩, ⟨25344,.quadratic (2833959138325403)⟩, ⟨25345,.quadratic (2833886437924103)⟩, ⟨25346,.quadratic (2833854710625673)⟩, ⟨25347,.quadratic (2833796094175534)⟩, ⟨25348,.quadratic (2833754820737569)⟩, ⟨25349,.quadratic (2833682038440857)⟩, ⟨25350,.quadratic (2833651408032806)⟩, ⟨25351,.quadratic (2833592906754610)⟩, ⟨25352,.quadratic (2833523744857966)⟩, ⟨25353,.quadratic (2833451360413904)⟩, ⟨30517,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21934,.truncation 3⟩, ⟨27896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18511,.truncation 4⟩, ⟨24091,.truncation 2⟩, ⟨25275,.neighbor⟩, ⟨25353,.truncation 2⟩, ⟨31317,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20849,.truncation 3⟩, ⟨21934,.neighbor⟩, ⟨27508,.truncation 1⟩, ⟨27896,.neighbor⟩, ⟨28696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18510,.truncation 4⟩, ⟨24091,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32117,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20848,.truncation 3⟩, ⟨21934,.neighbor⟩, ⟨27508,.truncation 1⟩, ⟨28696,.neighbor⟩, ⟨28770,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18510,.truncation 4⟩, ⟨24091,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32917,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20786,.truncation 3⟩, ⟨21934,.neighbor⟩, ⟨27508,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1367

namespace Stage1368

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18494,.truncation 4⟩, ⟨25263,.truncation 2⟩, ⟨25264,.quadratic (2838636729151233)⟩, ⟨25265,.quadratic (2838559669499332)⟩, ⟨25266,.quadratic (2838525037283466)⟩, ⟨25267,.quadratic (2838457320222910)⟩, ⟨25268,.quadratic (2838380547386327)⟩, ⟨25269,.quadratic (2838303868104675)⟩, ⟨25270,.quadratic (2838270181856247)⟩, ⟨25271,.quadratic (2838201339195522)⟩, ⟨25272,.quadratic (2838126035919422)⟩, ⟨25273,.quadratic (2838049738179604)⟩, ⟨25274,.quadratic (2838015906762681)⟩, ⟨25275,.quadratic (2837948791070405)⟩, ⟨25276,.quadratic (2837906308613854)⟩, ⟨25277,.quadratic (2837829924643509)⟩, ⟨25278,.quadratic (2837796142311868)⟩, ⟨25279,.quadratic (2837729139965838)⟩, ⟨25280,.quadratic (2837654133339379)⟩, ⟨25281,.quadratic (2837578132922694)⟩, ⟨25282,.quadratic (2837544807969097)⟩, ⟨25283,.quadratic (2837478202759450)⟩, ⟨25284,.quadratic (2837403579356889)⟩, ⟨25285,.quadratic (2837327962822188)⟩, ⟨25286,.quadratic (2837294990866420)⟩, ⟨25287,.quadratic (2837228593446536)⟩, ⟨25288,.quadratic (2837186943843178)⟩, ⟨25289,.quadratic (2837111242233920)⟩, ⟨25290,.quadratic (2837077826193795)⟩, ⟨25291,.quadratic (2837013073842697)⟩, ⟨25292,.quadratic (2836938749762499)⟩, ⟨25293,.quadratic (2836863434415422)⟩, ⟨25294,.quadratic (2836830975126648)⟩, ⟨25295,.quadratic (2836765097736941)⟩, ⟨25296,.quadratic (2836692259748249)⟩, ⟨25297,.quadratic (2836617331869004)⟩, ⟨25298,.quadratic (2836584730242570)⟩, ⟨25299,.quadratic (2836520600337765)⟩, ⟨25300,.quadratic (2836478691790123)⟩, ⟨25301,.quadratic (2836403680027275)⟩, ⟨25302,.quadratic (2836371125852684)⟩, ⟨25303,.quadratic (2836307106126034)⟩, ⟨25304,.quadratic (2836234574165501)⟩, ⟨25305,.quadratic (2836159950944361)⟩, ⟨25306,.quadratic (2836127860608774)⟩, ⟨25307,.quadratic (2836064250719455)⟩, ⟨25308,.quadratic (2835992107855495)⟩, ⟨25309,.quadratic (2835917873990569)⟩, ⟨25310,.quadratic (2835886145162165)⟩, ⟨25311,.quadratic (2835822738688744)⟩, ⟨25312,.quadratic (2835781677118253)⟩, ⟨25313,.quadratic (2835707359187600)⟩, ⟨25314,.quadratic (2835675174524678)⟩, ⟨25315,.quadratic (2835613441828609)⟩, ⟨25316,.quadratic (2835541606664098)⟩, ⟨25317,.quadratic (2835467679962485)⟩, ⟨25318,.quadratic (2835436457871674)⟩, ⟨25319,.quadratic (2835373573201553)⟩, ⟨25320,.quadratic (2835303241063543)⟩, ⟨25321,.quadratic (2835229706365794)⟩, ⟨25322,.quadratic (2835198355715726)⟩, ⟨25323,.quadratic (2835137246455998)⟩, ⟨25324,.quadratic (2835095932042384)⟩, ⟨25325,.quadratic (2835022314340287)⟩, ⟨25326,.quadratic (2834991002924392)⟩, ⟨25327,.quadratic (2834930005473200)⟩, ⟨25328,.quadratic (2834859989346530)⟩, ⟨25329,.quadratic (2834786765430726)⟩, ⟨25330,.quadratic (2834755924095729)⟩, ⟨25331,.quadratic (2834695350439549)⟩, ⟨25332,.quadratic (2834625729671005)⟩, ⟨25333,.quadratic (2834552900635958)⟩, ⟨25334,.quadratic (2834522428414116)⟩, ⟨25335,.quadratic (2834462060978300)⟩, ⟨25336,.quadratic (2834421613343860)⟩, ⟨25337,.quadratic (2834348703100093)⟩, ⟨25338,.quadratic (2834317770778636)⟩, ⟨25339,.quadratic (2834259100391328)⟩, ⟨25340,.quadratic (2834189800324560)⟩, ⟨25341,.quadratic (2834117286691221)⟩, ⟨25342,.quadratic (2834087325063380)⟩, ⟨25343,.quadratic (2834027499534920)⟩, ⟨30513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21919,.truncation 3⟩, ⟨27888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18493,.truncation 4⟩, ⟨24079,.truncation 2⟩, ⟨25263,.neighbor⟩, ⟨25343,.truncation 2⟩, ⟨31313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20833,.truncation 3⟩, ⟨21919,.neighbor⟩, ⟨27500,.truncation 1⟩, ⟨27888,.neighbor⟩, ⟨28688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18493,.truncation 4⟩, ⟨24079,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20833,.truncation 3⟩, ⟨21919,.neighbor⟩, ⟨27500,.truncation 1⟩, ⟨28688,.neighbor⟩, ⟨28766,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18493,.truncation 4⟩, ⟨24079,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20770,.truncation 3⟩, ⟨21919,.neighbor⟩, ⟨27500,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1368

private def plans : List Plan := [⟨Stage1367.overrides,Stage1367.pieces⟩, ⟨Stage1368.overrides,Stage1368.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1368 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3421 (ordinaryHeadBands% 3421,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1366 Rebate800OrdinaryScanReads1364To1366.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1366<headSlot k) (high : headSlot k≤1368) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1367 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1368 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1367=3421 by decide +kernel] at lower
  rw [show firstHeadScore 1368=3425 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3421≤k := lower.trans starts
  have beforeEnd : k<3433 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1366 1368
    Rebate800OrdinaryScanReads1364To1366.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1366To1368

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1368To1370

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1369

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18475,.truncation 4⟩, ⟨25251,.truncation 2⟩, ⟨25252,.quadratic (2839309542444819)⟩, ⟨25253,.quadratic (2839232372679900)⟩, ⟨25254,.quadratic (2839198973304832)⟩, ⟨25255,.quadratic (2839129596244421)⟩, ⟨25256,.quadratic (2839052715524926)⟩, ⟨25257,.quadratic (2838975924999706)⟩, ⟨25258,.quadratic (2838941951130857)⟩, ⟨25259,.quadratic (2838872961128266)⟩, ⟨25260,.quadratic (2838797544079242)⟩, ⟨25261,.quadratic (2838721133332434)⟩, ⟨25262,.quadratic (2838688538054502)⟩, ⟨25263,.quadratic (2838619755055986)⟩, ⟨25264,.quadratic (2838578098589671)⟩, ⟨25265,.quadratic (2838501602056295)⟩, ⟨25266,.quadratic (2838467532056201)⟩, ⟨25267,.quadratic (2838400378579669)⟩, ⟨25268,.quadratic (2838325257073072)⟩, ⟨25269,.quadratic (2838249142095658)⟩, ⟨25270,.quadratic (2838217048308143)⟩, ⟨25271,.quadratic (2838148770416815)⟩, ⟨25272,.quadratic (2838074030896499)⟩, ⟨25273,.quadratic (2837998298504924)⟩, ⟨25274,.quadratic (2837965032033346)⟩, ⟨25275,.quadratic (2837898481511620)⟩, ⟨25276,.quadratic (2837857655375094)⟩, ⟨25277,.quadratic (2837781838427890)⟩, ⟨25278,.quadratic (2837749657413501)⟩, ⟨25279,.quadratic (2837683221906564)⟩, ⟨25280,.quadratic (2837608781134119)⟩, ⟨25281,.quadratic (2837533348879456)⟩, ⟨25282,.quadratic (2837500590942345)⟩, ⟨25283,.quadratic (2837434553814305)⟩, ⟨25284,.quadratic (2837361592996341)⟩, ⟨25285,.quadratic (2837286546397959)⟩, ⟨25286,.quadratic (2837255181019207)⟩, ⟨25287,.quadratic (2837189353242475)⟩, ⟨25288,.quadratic (2837148271788519)⟩, ⟨25289,.quadratic (2837073141292885)⟩, ⟨25290,.quadratic (2837040295313807)⟩, ⟨25291,.quadratic (2836976113118920)⟩, ⟨25292,.quadratic (2836903456953273)⟩, ⟨25293,.quadratic (2836828713748522)⟩, ⟨25294,.quadratic (2836797863500253)⟩, ⟨25295,.quadratic (2836732557276648)⟩, ⟨25296,.quadratic (2836660288815387)⟩, ⟨25297,.quadratic (2836585933554943)⟩, ⟨25298,.quadratic (2836553902666733)⟩, ⟨25299,.quadratic (2836490344062093)⟩, ⟨25300,.quadratic (2836450108084689)⟩, ⟨25301,.quadratic (2836375669686150)⟩, ⟨25302,.quadratic (2836344732081771)⟩, ⟨25303,.quadratic (2836281284878987)⟩, ⟨25304,.quadratic (2836209323919623)⟩, ⟨25305,.quadratic (2836135274819320)⟩, ⟨25306,.quadratic (2836103756365480)⟩, ⟨25307,.quadratic (2836040718980515)⟩, ⟨25308,.quadratic (2835970254348935)⟩, ⟨25309,.quadratic (2835896595862829)⟩, ⟨25310,.quadratic (2835866482631570)⟩, ⟨25311,.quadratic (2835803650464240)⟩, ⟨25312,.quadratic (2835763161905823)⟩, ⟨25313,.quadratic (2835689420655566)⟩, ⟨25314,.quadratic (2835657809341265)⟩, ⟨25315,.quadratic (2835596651554648)⟩, ⟨25316,.quadratic (2835526500726795)⟩, ⟨25317,.quadratic (2835453151820937)⟩, ⟨25318,.quadratic (2835423557920363)⟩, ⟨25319,.quadratic (2835361250135455)⟩, ⟨25320,.quadratic (2835291493151551)⟩, ⟨25321,.quadratic (2835218537049154)⟩, ⟨25322,.quadratic (2835187762135103)⟩, ⟨25323,.quadratic (2835127231082817)⟩, ⟨25324,.quadratic (2835087606916493)⟩, ⟨25325,.quadratic (2835014569039034)⟩, ⟨25326,.quadratic (2834984889244802)⟩, ⟨25327,.quadratic (2834924471727380)⟩, ⟨25328,.quadratic (2834855033137616)⟩, ⟨25329,.quadratic (2834782390444615)⟩, ⟨25330,.quadratic (2834752127259200)⟩, ⟨25331,.quadratic (2834692134298848)⟩, ⟨25332,.quadratic (2834624209874609)⟩, ⟨25333,.quadratic (2834551963619180)⟩, ⟨30509,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21905,.truncation 3⟩, ⟨27880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18475,.truncation 4⟩, ⟨24067,.truncation 2⟩, ⟨25251,.neighbor⟩, ⟨25333,.truncation 2⟩, ⟨31309,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20817,.truncation 3⟩, ⟨21905,.neighbor⟩, ⟨27492,.truncation 1⟩, ⟨27880,.neighbor⟩, ⟨28680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18475,.truncation 4⟩, ⟨24067,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32109,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20817,.truncation 3⟩, ⟨21905,.neighbor⟩, ⟨27492,.truncation 1⟩, ⟨28680,.neighbor⟩, ⟨28760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18475,.truncation 4⟩, ⟨24067,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32909,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20754,.truncation 3⟩, ⟨21905,.neighbor⟩, ⟨27492,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1369

namespace Stage1370

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18459,.truncation 4⟩, ⟨25239,.truncation 2⟩, ⟨25240,.quadratic (2839981457560858)⟩, ⟨25241,.quadratic (2839904179571061)⟩, ⟨25242,.quadratic (2839870504745998)⟩, ⟨25243,.quadratic (2839800981501552)⟩, ⟨25244,.quadratic (2839723994131724)⟩, ⟨25245,.quadratic (2839647093777065)⟩, ⟨25246,.quadratic (2839614357192497)⟩, ⟨25247,.quadratic (2839543715212038)⟩, ⟨25248,.quadratic (2839468185857640)⟩, ⟨25249,.quadratic (2839391664371100)⟩, ⟨25250,.quadratic (2839358784264932)⟩, ⟨25251,.quadratic (2839289856215857)⟩, ⟨25252,.quadratic (2839249019104345)⟩, ⟨25253,.quadratic (2839172410673310)⟩, ⟨25254,.quadratic (2839139571892900)⟩, ⟨25255,.quadratic (2839070756734643)⟩, ⟨25256,.quadratic (2838995520836819)⟩, ⟨25257,.quadratic (2838919292622378)⟩, ⟨25258,.quadratic (2838886907184484)⟩, ⟨25259,.quadratic (2838818480484527)⟩, ⟨25260,.quadratic (2838743625547645)⟩, ⟨25261,.quadratic (2838667778523340)⟩, ⟨25262,.quadratic (2838635746048855)⟩, ⟨25263,.quadratic (2838567526799345)⟩, ⟨25264,.quadratic (2838527520572896)⟩, ⟨25265,.quadratic (2838451588811492)⟩, ⟨25266,.quadratic (2838419110359789)⟩, ⟨25267,.quadratic (2838352521833894)⟩, ⟨25268,.quadratic (2838277964328532)⟩, ⟨25269,.quadratic (2838202415087570)⟩, ⟨25270,.quadratic (2838170886559500)⟩, ⟨25271,.quadratic (2838103174465665)⟩, ⟨25272,.quadratic (2838030090665302)⟩, ⟨25273,.quadratic (2837954925983796)⟩, ⟨25274,.quadratic (2837923260357450)⟩, ⟨25275,.quadratic (2837857277613852)⟩, ⟨25276,.quadratic (2837817017955345)⟩, ⟨25277,.quadratic (2837741770152858)⟩, ⟨25278,.quadratic (2837710157230946)⟩, ⟨25279,.quadratic (2837644290217767)⟩, ⟨25280,.quadratic (2837571510982130)⟩, ⟨25281,.quadratic (2837496649398189)⟩, ⟨25282,.quadratic (2837465497364992)⟩, ⟨25283,.quadratic (2837400030125190)⟩, ⟨25284,.quadratic (2837327637537537)⟩, ⟨25285,.quadratic (2837253162235442)⟩, ⟨25286,.quadratic (2837222366674679)⟩, ⟨25287,.quadratic (2837157108942736)⟩, ⟨25288,.quadratic (2837117694028718)⟩, ⟨25289,.quadratic (2837043135494515)⟩, ⟨25290,.quadratic (2837011897027090)⟩, ⟨25291,.quadratic (2836948285941733)⟩, ⟨25292,.quadratic (2836876199218291)⟩, ⟨25293,.quadratic (2836802028576985)⟩, ⟨25294,.quadratic (2836771748903160)⟩, ⟨25295,.quadratic (2836707014123826)⟩, ⟨25296,.quadratic (2836636417003753)⟩, ⟨25297,.quadratic (2836562635282287)⟩, ⟨25298,.quadratic (2836532219727297)⟩, ⟨25299,.quadratic (2836469233670362)⟩, ⟨25300,.quadratic (2836429569137471)⟩, ⟨25301,.quadratic (2836355705334805)⟩, ⟨25302,.quadratic (2836325339768879)⟩, ⟨25303,.quadratic (2836262465588263)⟩, ⟨25304,.quadratic (2836192182101093)⟩, ⟨25305,.quadratic (2836118708948601)⟩, ⟨25306,.quadratic (2836088805128159)⟩, ⟨25307,.quadratic (2836026342774812)⟩, ⟨25308,.quadratic (2835956451388339)⟩, ⟨25309,.quadratic (2835883370087817)⟩, ⟨25310,.quadratic (2835853830845710)⟩, ⟨25311,.quadratic (2835791574378586)⟩, ⟨25312,.quadratic (2835752769157299)⟩, ⟨25313,.quadratic (2835679606236461)⟩, ⟨25314,.quadratic (2835649622331855)⟩, ⟨25315,.quadratic (2835589042154279)⟩, ⟨25316,.quadratic (2835519466897558)⟩, ⟨25317,.quadratic (2835446697003210)⟩, ⟨25318,.quadratic (2835417679057742)⟩, ⟨25319,.quadratic (2835355949999178)⟩, ⟨25320,.quadratic (2835287882526493)⟩, ⟨25321,.quadratic (2835215506839770)⟩, ⟨25322,.quadratic (2835186363157217)⟩, ⟨25323,.quadratic (2835126412714070)⟩, ⟨25324,.quadratic (2835087366484726)⟩, ⟨30505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21893,.truncation 3⟩, ⟨27872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18458,.truncation 4⟩, ⟨24055,.truncation 2⟩, ⟨25239,.neighbor⟩, ⟨25325,.truncation 2⟩, ⟨31305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20801,.truncation 3⟩, ⟨21893,.neighbor⟩, ⟨27484,.truncation 1⟩, ⟨27872,.neighbor⟩, ⟨28672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18457,.truncation 4⟩, ⟨24055,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20801,.truncation 3⟩, ⟨21893,.neighbor⟩, ⟨27484,.truncation 1⟩, ⟨28672,.neighbor⟩, ⟨28754,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18457,.truncation 4⟩, ⟨24055,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20738,.truncation 3⟩, ⟨21893,.neighbor⟩, ⟨27484,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1370

private def plans : List Plan := [⟨Stage1369.overrides,Stage1369.pieces⟩, ⟨Stage1370.overrides,Stage1370.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1370 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3429 (ordinaryHeadBands% 3429,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1368 Rebate800OrdinaryScanReads1366To1368.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1368<headSlot k) (high : headSlot k≤1370) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1369 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1370 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1369=3429 by decide +kernel] at lower
  rw [show firstHeadScore 1370=3433 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3429≤k := lower.trans starts
  have beforeEnd : k<3441 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1368 1370
    Rebate800OrdinaryScanReads1366To1368.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1368To1370

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1370To1372

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1371

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18441,.truncation 4⟩, ⟨25227,.truncation 2⟩, ⟨25228,.quadratic (2840652492149300)⟩, ⟨25229,.quadratic (2840575106191972)⟩, ⟨25230,.quadratic (2840542642964919)⟩, ⟨25231,.quadratic (2840471484761482)⟩, ⟨25232,.quadratic (2840394390290431)⟩, ⟨25233,.quadratic (2840317380850658)⟩, ⟨25234,.quadratic (2840284353318185)⟩, ⟨25235,.quadratic (2840213584919246)⟩, ⟨25236,.quadratic (2840137942392028)⟩, ⟨25237,.quadratic (2840061310103891)⟩, ⟨25238,.quadratic (2840029644805150)⟩, ⟨25239,.quadratic (2839959076445136)⟩, ⟨25240,.quadratic (2839919055873517)⟩, ⟨25241,.quadratic (2839842337862424)⟩, ⟨25242,.quadratic (2839809222001909)⟩, ⟨25243,.quadratic (2839740258955254)⟩, ⟨25244,.quadratic (2839664910203707)⟩, ⟨25245,.quadratic (2839588570556682)⟩, ⟨25246,.quadratic (2839557411248634)⟩, ⟨25247,.quadratic (2839487330953059)⟩, ⟨25248,.quadratic (2839412362012277)⟩, ⟨25249,.quadratic (2839336402062701)⟩, ⟨25250,.quadratic (2839304082780406)⟩, ⟨25251,.quadratic (2839235716925911)⟩, ⟨25252,.quadratic (2839196523878162)⟩, ⟨25253,.quadratic (2839120478360686)⟩, ⟨25254,.quadratic (2839089227401461)⟩, ⟨25255,.quadratic (2839020975709993)⟩, ⟨25256,.quadratic (2838946302103101)⟩, ⟨25257,.quadratic (2838870638077627)⟩, ⟨25258,.quadratic (2838838815729808)⟩, ⟨25259,.quadratic (2838770952960110)⟩, ⟨25260,.quadratic (2838697747241778)⟩, ⟨25261,.quadratic (2838622465376681)⟩, ⟨25262,.quadratic (2838592023567524)⟩, ⟨25263,.quadratic (2838524369893840)⟩, ⟨25264,.quadratic (2838484928340188)⟩, ⟨25265,.quadratic (2838409563001428)⟩, ⟨25266,.quadratic (2838377650543009)⟩, ⟨25267,.quadratic (2838311628751900)⟩, ⟨25268,.quadratic (2838238726318651)⟩, ⟨25269,.quadratic (2838163745767976)⟩, ⟨25270,.quadratic (2838133817953714)⟩, ⟨25271,.quadratic (2838066674048513)⟩, ⟨25272,.quadratic (2837994156955226)⟩, ⟨25273,.quadratic (2837919562151114)⟩, ⟨25274,.quadratic (2837888465152844)⟩, ⟨25275,.quadratic (2837823051148199)⟩, ⟨25276,.quadratic (2837784451832846)⟩, ⟨25277,.quadratic (2837709774882901)⟩, ⟨25278,.quadratic (2837679766414909)⟩, ⟨25279,.quadratic (2837614469178079)⟩, ⟨25280,.quadratic (2837542258079930)⟩, ⟨25281,.quadratic (2837467967611944)⟩, ⟨25282,.quadratic (2837437385079851)⟩, ⟨25283,.quadratic (2837372487829153)⟩, ⟨25284,.quadratic (2837301760417874)⟩, ⟨25285,.quadratic (2837227857022086)⟩, ⟨25286,.quadratic (2837198667601163)⟩, ⟨25287,.quadratic (2837133981121906)⟩, ⟨25288,.quadratic (2837095135706615)⟩, ⟨25289,.quadratic (2837021149910307)⟩, ⟨25290,.quadratic (2836990481999487)⟩, ⟨25291,.quadratic (2836927442382651)⟩, ⟨25292,.quadratic (2836857026160404)⟩, ⟨25293,.quadratic (2836783429532034)⟩, ⟨25294,.quadratic (2836754764131595)⟩, ⟨25295,.quadratic (2836690602416012)⟩, ⟨25296,.quadratic (2836620577268892)⟩, ⟨25297,.quadratic (2836547370711050)⟩, ⟨25298,.quadratic (2836517527446404)⟩, ⟨25299,.quadratic (2836455115136106)⟩, ⟨25300,.quadratic (2836417127020521)⟩, ⟨25301,.quadratic (2836343839669751)⟩, ⟨25302,.quadratic (2836315088162749)⟩, ⟨25303,.quadratic (2836252789801839)⟩, ⟨25304,.quadratic (2836183079854622)⟩, ⟨25305,.quadratic (2836110184420076)⟩, ⟨25306,.quadratic (2836080855035586)⟩, ⟨25307,.quadratic (2836018969105081)⟩, ⟨25308,.quadratic (2835950760180153)⟩, ⟨25309,.quadratic (2835878257623694)⟩, ⟨25310,.quadratic (2835850344784110)⟩, ⟨25311,.quadratic (2835788666443606)⟩, ⟨25312,.quadratic (2835750437355294)⟩, ⟨25313,.quadratic (2835677854035930)⟩, ⟨25314,.quadratic (2835648446924916)⟩, ⟨25315,.quadratic (2835588446148202)⟩, ⟨30501,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21879,.truncation 3⟩, ⟨27864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18441,.truncation 4⟩, ⟨24043,.truncation 2⟩, ⟨25227,.neighbor⟩, ⟨25315,.truncation 2⟩, ⟨31301,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20786,.truncation 3⟩, ⟨21879,.neighbor⟩, ⟨27476,.truncation 1⟩, ⟨27864,.neighbor⟩, ⟨28664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18441,.truncation 4⟩, ⟨24043,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32101,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20785,.truncation 3⟩, ⟨21879,.neighbor⟩, ⟨27476,.truncation 1⟩, ⟨28664,.neighbor⟩, ⟨28749,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18440,.truncation 4⟩, ⟨24043,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32901,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20722,.truncation 3⟩, ⟨21879,.neighbor⟩, ⟨27476,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1371

namespace Stage1372

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18423,.truncation 4⟩, ⟨25215,.truncation 2⟩, ⟨25216,.quadratic (2841322656482569)⟩, ⟨25217,.quadratic (2841245163924108)⟩, ⟨25218,.quadratic (2841212410736786)⟩, ⟨25219,.quadratic (2841141119266321)⟩, ⟨25220,.quadratic (2841063919800859)⟩, ⟨25221,.quadratic (2840986802344261)⟩, ⟨25222,.quadratic (2840954982892066)⟩, ⟨25223,.quadratic (2840882581575669)⟩, ⟨25224,.quadratic (2840806828142840)⟩, ⟨25225,.quadratic (2840730086668167)⟩, ⟨25226,.quadratic (2840698132386462)⟩, ⟨25227,.quadratic (2840627426081737)⟩, ⟨25228,.quadratic (2840588220266274)⟩, ⟨25229,.quadratic (2840511392463290)⟩, ⟨25230,.quadratic (2840479486908690)⟩, ⟨25231,.quadratic (2840408887389914)⟩, ⟨25232,.quadratic (2840333425234868)⟩, ⟨25233,.quadratic (2840256975028865)⟩, ⟨25234,.quadratic (2840225520276004)⟩, ⟨25235,.quadratic (2840155311886256)⟩, ⟨25236,.quadratic (2840080228003840)⟩, ⟨25237,.quadratic (2840004155697724)⟩, ⟨25238,.quadratic (2839973049442160)⟩, ⟨25239,.quadratic (2839903041696263)⟩, ⟨25240,.quadratic (2839864658913618)⟩, ⟨25241,.quadratic (2839788501812972)⟩, ⟨25242,.quadratic (2839756962274173)⟩, ⟨25243,.quadratic (2839688561203561)⟩, ⟨25244,.quadratic (2839613773368923)⟩, ⟨25245,.quadratic (2839537995860410)⟩, ⟨25246,.quadratic (2839507397961394)⟩, ⟨25247,.quadratic (2839437880024692)⟩, ⟨25248,.quadratic (2839364554066307)⟩, ⟨25249,.quadratic (2839289157495757)⟩, ⟨25250,.quadratic (2839258425127060)⟩, ⟨25251,.quadratic (2839190622919766)⟩, ⟨25252,.quadratic (2839151992407723)⟩, ⟨25253,.quadratic (2839076511465494)⟩, ⟨25254,.quadratic (2839045823909928)⟩, ⟨25255,.quadratic (2838978136773093)⟩, ⟨25256,.quadratic (2838905111791468)⟩, ⟨25257,.quadratic (2838830013609837)⟩, ⟨25258,.quadratic (2838799781465769)⟩, ⟨25259,.quadratic (2838732485206501)⟩, ⟨25260,.quadratic (2838659844781697)⟩, ⟨25261,.quadratic (2838585130317964)⟩, ⟨25262,.quadratic (2838555255572938)⟩, ⟨25263,.quadratic (2838488169043769)⟩, ⟨25264,.quadratic (2838450381523308)⟩, ⟨25265,.quadratic (2838375585605401)⟩, ⟨25266,.quadratic (2838345273192589)⟩, ⟨25267,.quadratic (2838279819834435)⟩, ⟨25268,.quadratic (2838207484188964)⟩, ⟨25269,.quadratic (2838133073697073)⟩, ⟨25270,.quadratic (2838103714268802)⟩, ⟨25271,.quadratic (2838037138991226)⟩, ⟨25272,.quadratic (2837966280876964)⟩, ⟨25273,.quadratic (2837892256745157)⟩, ⟨25274,.quadratic (2837862762680174)⟩, ⟨25275,.quadratic (2837797918396087)⟩, ⟨25276,.quadratic (2837759887133620)⟩, ⟨25277,.quadratic (2837685781244960)⟩, ⟨25278,.quadratic (2837656342115007)⟩, ⟨25279,.quadratic (2837591615010573)⟩, ⟨25280,.quadratic (2837521067869568)⟩, ⟨25281,.quadratic (2837447349481957)⟩, ⟨25282,.quadratic (2837418371866324)⟩, ⟨25283,.quadratic (2837354045891942)⟩, ⟨25284,.quadratic (2837283888421247)⟩, ⟨25285,.quadratic (2837210558236493)⟩, ⟨25286,.quadratic (2837181939528249)⟩, ⟨25287,.quadratic (2837117825033104)⟩, ⟨25288,.quadratic (2837080649366620)⟩, ⟨25289,.quadratic (2837007238149533)⟩, ⟨25290,.quadratic (2836978183550021)⟩, ⟨25291,.quadratic (2836915717718809)⟩, ⟨25292,.quadratic (2836845873700953)⟩, ⟨25293,.quadratic (2836772852739253)⟩, ⟨25294,.quadratic (2836744760266771)⟩, ⟨25295,.quadratic (2836681173084894)⟩, ⟨25296,.quadratic (2836612823365038)⟩, ⟨25297,.quadratic (2836540193790303)⟩, ⟨25298,.quadratic (2836511963819223)⟩, ⟨25299,.quadratic (2836450128048563)⟩, ⟨25300,.quadratic (2836412713888325)⟩, ⟨25301,.quadratic (2836340004669040)⟩, ⟨25302,.quadratic (2836311827816129)⟩, ⟨25303,.quadratic (2836250106395006)⟩, ⟨25304,.quadratic (2836182078181325)⟩, ⟨25305,.quadratic (2836109762079104)⟩, ⟨30497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21864,.truncation 3⟩, ⟨27856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18423,.truncation 4⟩, ⟨24031,.truncation 2⟩, ⟨25215,.neighbor⟩, ⟨25305,.truncation 2⟩, ⟨31297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20770,.truncation 3⟩, ⟨21864,.neighbor⟩, ⟨27468,.truncation 1⟩, ⟨27856,.neighbor⟩, ⟨28656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18423,.truncation 4⟩, ⟨24031,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20769,.truncation 3⟩, ⟨21864,.neighbor⟩, ⟨27468,.truncation 1⟩, ⟨28656,.neighbor⟩, ⟨28744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18422,.truncation 4⟩, ⟨24031,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20706,.truncation 3⟩, ⟨21864,.neighbor⟩, ⟨27468,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1372

private def plans : List Plan := [⟨Stage1371.overrides,Stage1371.pieces⟩, ⟨Stage1372.overrides,Stage1372.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1372 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3437 (ordinaryHeadBands% 3437,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1370 Rebate800OrdinaryScanReads1368To1370.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1370<headSlot k) (high : headSlot k≤1372) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1371 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1372 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1371=3437 by decide +kernel] at lower
  rw [show firstHeadScore 1372=3441 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3437≤k := lower.trans starts
  have beforeEnd : k<3449 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1370 1372
    Rebate800OrdinaryScanReads1368To1370.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1370To1372

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1372To1374

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1373

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18406,.truncation 4⟩, ⟨25203,.truncation 2⟩, ⟨25204,.quadratic (2841991955039488)⟩, ⟨25205,.quadratic (2841914355883106)⟩, ⟨25206,.quadratic (2841882805954381)⟩, ⟨25207,.quadratic (2841809887599408)⟩, ⟨25208,.quadratic (2841732583278870)⟩, ⟨25209,.quadratic (2841655357987384)⟩, ⟨25210,.quadratic (2841623251409606)⟩, ⟨25211,.quadratic (2841550721378099)⟩, ⟨25212,.quadratic (2841474857496456)⟩, ⟨25213,.quadratic (2841398006705929)⟩, ⟨25214,.quadratic (2841367247858288)⟩, ⟨25215,.quadratic (2841294913146944)⟩, ⟨25216,.quadratic (2841256518212523)⟩, ⟨25217,.quadratic (2841179582064896)⟩, ⟨25218,.quadratic (2841147384953567)⟩, ⟨25219,.quadratic (2841076650667528)⟩, ⟨25220,.quadratic (2841001077249716)⟩, ⟨25221,.quadratic (2840924517145107)⟩, ⟨25222,.quadratic (2840894270432051)⟩, ⟨25223,.quadratic (2840822427693656)⟩, ⟨25224,.quadratic (2840747231271883)⟩, ⟨25225,.quadratic (2840671048277318)⟩, ⟨25226,.quadratic (2840639651801674)⟩, ⟨25227,.quadratic (2840569504437862)⟩, ⟨25228,.quadratic (2840531930031745)⟩, ⟨25229,.quadratic (2840455661465773)⟩, ⟨25230,.quadratic (2840425327590173)⟩, ⟨25231,.quadratic (2840355288495429)⟩, ⟨25232,.quadratic (2840280385410745)⟩, ⟨25233,.quadratic (2840204495389421)⟩, ⟨25234,.quadratic (2840173599908506)⟩, ⟨25235,.quadratic (2840103952423766)⟩, ⟨25236,.quadratic (2840030505579617)⟩, ⟨25237,.quadratic (2839954994784099)⟩, ⟨25238,.quadratic (2839925464253212)⟩, ⟨25239,.quadratic (2839856018646757)⟩, ⟨25240,.quadratic (2839818196958556)⟩, ⟨25241,.quadratic (2839742602460857)⟩, ⟨25242,.quadratic (2839711624616093)⟩, ⟨25243,.quadratic (2839643786084888)⟩, ⟨25244,.quadratic (2839570640220334)⟩, ⟨25245,.quadratic (2839495426476435)⟩, ⟨25246,.quadratic (2839466414613456)⟩, ⟨25247,.quadratic (2839397460946660)⟩, ⟨25248,.quadratic (2839324698192827)⟩, ⟨25249,.quadratic (2839249866880614)⟩, ⟨25250,.quadratic (2839219698646831)⟩, ⟨25251,.quadratic (2839152461927025)⟩, ⟨25252,.quadratic (2839115479398976)⟩, ⟨25253,.quadratic (2839040565276997)⟩, ⟨25254,.quadratic (2839011467802612)⟩, ⟨25255,.quadratic (2838944347584213)⟩, ⟨25256,.quadratic (2838871888123715)⟩, ⟨25257,.quadratic (2838797358072881)⟩, ⟨25258,.quadratic (2838767693525018)⟩, ⟨25259,.quadratic (2838700964654578)⟩, ⟨25260,.quadratic (2838629977079115)⟩, ⟨25261,.quadratic (2838555832216804)⟩, ⟨25262,.quadratic (2838527556076313)⟩, ⟨25263,.quadratic (2838461037868357)⟩, ⟨25264,.quadratic (2838423817043225)⟩, ⟨25265,.quadratic (2838349591004367)⟩, ⟨25266,.quadratic (2838319846662387)⟩, ⟨25267,.quadratic (2838254961876986)⟩, ⟨25268,.quadratic (2838184283857747)⟩, ⟨25269,.quadratic (2838110443983476)⟩, ⟨25270,.quadratic (2838082686124085)⟩, ⟨25271,.quadratic (2838016680709507)⟩, ⟨25272,.quadratic (2837946390704499)⟩, ⟨25273,.quadratic (2837872937807884)⟩, ⟨25274,.quadratic (2837844013063184)⟩, ⟨25275,.quadratic (2837779738935582)⟩, ⟨25276,.quadratic (2837743370798603)⟩, ⟨25277,.quadratic (2837669837462479)⟩, ⟨25278,.quadratic (2837642002201918)⟩, ⟨25279,.quadratic (2837577846887907)⟩, ⟨25280,.quadratic (2837507870213490)⟩, ⟨25281,.quadratic (2837434725601994)⟩, ⟨25282,.quadratic (2837406318949780)⟩, ⟨25283,.quadratic (2837342565680098)⟩, ⟨25284,.quadratic (2837274076912498)⟩, ⟨25285,.quadratic (2837201321808746)⟩, ⟨25286,.quadratic (2837174315837558)⟩, ⟨25287,.quadratic (2837110775912553)⟩, ⟨25288,.quadratic (2837074172743786)⟩, ⟨25289,.quadratic (2837001337723495)⟩, ⟨25290,.quadratic (2836972856495870)⟩, ⟨25291,.quadratic (2836910965917234)⟩, ⟨25292,.quadratic (2836842796459756)⟩, ⟨25293,.quadratic (2836770352893743)⟩, ⟨25294,.quadratic (2836743872724456)⟩, ⟨25295,.quadratic (2836680862597020)⟩, ⟨30493,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21852,.truncation 3⟩, ⟨27848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18405,.truncation 4⟩, ⟨24019,.truncation 2⟩, ⟨25203,.neighbor⟩, ⟨25296,.truncation 2⟩, ⟨31293,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20754,.truncation 3⟩, ⟨21852,.neighbor⟩, ⟨27460,.truncation 1⟩, ⟨27848,.neighbor⟩, ⟨28648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18405,.truncation 4⟩, ⟨24019,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32093,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20753,.truncation 3⟩, ⟨21852,.neighbor⟩, ⟨27460,.truncation 1⟩, ⟨28648,.neighbor⟩, ⟨28738,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18404,.truncation 4⟩, ⟨24019,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32893,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20691,.truncation 3⟩, ⟨20695,.neighbor⟩, ⟨20696,.truncation 3⟩, ⟨20698,.neighbor⟩, ⟨20699,.truncation 3⟩, ⟨20700,.neighbor⟩, ⟨20702,.truncation 3⟩, ⟨21852,.neighbor⟩, ⟨27460,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1373

namespace Stage1374

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18389,.truncation 4⟩, ⟨25191,.truncation 2⟩, ⟨25192,.quadratic (2842660394214655)⟩, ⟨25193,.quadratic (2842582689158850)⟩, ⟨25194,.quadratic (2842550843404132)⟩, ⟨25195,.quadratic (2842477808849400)⟩, ⟨25196,.quadratic (2842400399995527)⟩, ⟨25197,.quadratic (2842323068038899)⟩, ⟨25198,.quadratic (2842292150501518)⟩, ⟨25199,.quadratic (2842217998237133)⟩, ⟨25200,.quadratic (2842142024911296)⟩, ⟨25201,.quadratic (2842065066275469)⟩, ⟨25202,.quadratic (2842034014202813)⟩, ⟨25203,.quadratic (2841961549914844)⟩, ⟨25204,.quadratic (2841923964362163)⟩, ⟨25205,.quadratic (2841846919821564)⟩, ⟨25206,.quadratic (2841815924421110)⟩, ⟨25207,.quadratic (2841743561499681)⟩, ⟨25208,.quadratic (2841667877216525)⟩, ⟨25209,.quadratic (2841591207580321)⟩, ⟨25210,.quadratic (2841560664192851)⟩, ⟨25211,.quadratic (2841488690874704)⟩, ⟨25212,.quadratic (2841413382021377)⟩, ⟨25213,.quadratic (2841337087967594)⟩, ⟨25214,.quadratic (2841306885320326)⟩, ⟨25215,.quadratic (2841235108007696)⟩, ⟨25216,.quadratic (2841198338249606)⟩, ⟨25217,.quadratic (2841121959779178)⟩, ⟨25218,.quadratic (2841091334361387)⟩, ⟨25219,.quadratic (2841021158908462)⟩, ⟨25220,.quadratic (2840946142843086)⟩, ⟨25221,.quadratic (2840870141221763)⟩, ⟨25222,.quadratic (2840840452392632)⟩, ⟨25223,.quadratic (2840769169009535)⟩, ⟨25224,.quadratic (2840695603175769)⟩, ⟨25225,.quadratic (2840619979620746)⟩, ⟨25226,.quadratic (2840590153876302)⟩, ⟨25227,.quadratic (2840520567226127)⟩, ⟨25228,.quadratic (2840483552391331)⟩, ⟨25229,.quadratic (2840407844608916)⟩, ⟨25230,.quadratic (2840378070588114)⟩, ⟨25231,.quadratic (2840308592561878)⟩, ⟨25232,.quadratic (2840235325442540)⟩, ⟨25233,.quadratic (2840159997395051)⟩, ⟨25234,.quadratic (2840130676744806)⟩, ⟨25235,.quadratic (2840061591579134)⟩, ⟨25236,.quadratic (2839988706073227)⟩, ⟨25237,.quadratic (2839913758265519)⟩, ⟨25238,.quadratic (2839884789741217)⟩, ⟨25239,.quadratic (2839815907296172)⟩, ⟨25240,.quadratic (2839779726991713)⟩, ⟨25241,.quadratic (2839704696940445)⟩, ⟨25242,.quadratic (2839675304673563)⟩, ⟨25243,.quadratic (2839608031342526)⟩, ⟨25244,.quadratic (2839535449300343)⟩, ⟨25245,.quadratic (2839460801788893)⟩, ⟨25246,.quadratic (2839432355127540)⟩, ⟨25247,.quadratic (2839363967355450)⟩, ⟨25248,.quadratic (2839292851555032)⟩, ⟨25249,.quadratic (2839218587790556)⟩, ⟨25250,.quadratic (2839190008980184)⟩, ⟨25251,.quadratic (2839123339422172)⟩, ⟨25252,.quadratic (2839086922495453)⟩, ⟨25253,.quadratic (2839012576684995)⟩, ⟨25254,.quadratic (2838984046565239)⟩, ⟨25255,.quadratic (2838917493624367)⟩, ⟨25256,.quadratic (2838846685659433)⟩, ⟨25257,.quadratic (2838772725030402)⟩, ⟨25258,.quadratic (2838744657576088)⟩, ⟨25259,.quadratic (2838678496971928)⟩, ⟨25260,.quadratic (2838608076007881)⟩, ⟨25261,.quadratic (2838534500970327)⟩, ⟨25262,.quadratic (2838506792738546)⟩, ⟨25263,.quadratic (2838440843245957)⟩, ⟨25264,.quadratic (2838405278837788)⟩, ⟨25265,.quadratic (2838331623589834)⟩, ⟨25266,.quadratic (2838303479600110)⟩, ⟨25267,.quadratic (2838239164701271)⟩, ⟨25268,.quadratic (2838169055231541)⟩, ⟨25269,.quadratic (2838095787063865)⟩, ⟨25270,.quadratic (2838068598680106)⟩, ⟨25271,.quadratic (2838003163935721)⟩, ⟨25272,.quadratic (2837934536311177)⟩, ⟨25273,.quadratic (2837861656530813)⟩, ⟨25274,.quadratic (2837834334705638)⟩, ⟨25275,.quadratic (2837770633086744)⟩, ⟨25276,.quadratic (2837734835646757)⟩, ⟨25277,.quadratic (2837661876587526)⟩, ⟨25278,.quadratic (2837634612925415)⟩, ⟨25279,.quadratic (2837571031099382)⟩, ⟨25280,.quadratic (2837502722147231)⟩, ⟨25281,.quadratic (2837430153145552)⟩, ⟨25282,.quadratic (2837403358465294)⟩, ⟨25283,.quadratic (2837340180482034)⟩, ⟨25284,.quadratic (2837272264625270)⟩, ⟨25285,.quadratic (2837200086130003)⟩, ⟨25286,.quadratic (2837173653747633)⟩, ⟨25287,.quadratic (2837110689589502)⟩, ⟨30489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21838,.truncation 3⟩, ⟨27840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18389,.truncation 4⟩, ⟨24007,.truncation 2⟩, ⟨25191,.neighbor⟩, ⟨25287,.truncation 2⟩, ⟨31289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20738,.truncation 3⟩, ⟨20739,.neighbor⟩, ⟨20741,.truncation 3⟩, ⟨21838,.neighbor⟩, ⟨27452,.truncation 1⟩, ⟨27840,.neighbor⟩, ⟨28640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18388,.truncation 4⟩, ⟨24007,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20737,.truncation 3⟩, ⟨21838,.neighbor⟩, ⟨27452,.truncation 1⟩, ⟨28640,.neighbor⟩, ⟨28732,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18387,.truncation 4⟩, ⟨24007,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20674,.truncation 3⟩, ⟨20681,.neighbor⟩, ⟨20682,.truncation 3⟩, ⟨20683,.neighbor⟩, ⟨20684,.truncation 3⟩, ⟨20687,.neighbor⟩, ⟨20688,.truncation 3⟩, ⟨21838,.neighbor⟩, ⟨27452,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1374

private def plans : List Plan := [⟨Stage1373.overrides,Stage1373.pieces⟩, ⟨Stage1374.overrides,Stage1374.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1374 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3445 (ordinaryHeadBands% 3445,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1372 Rebate800OrdinaryScanReads1370To1372.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1372<headSlot k) (high : headSlot k≤1374) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1373 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1374 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1373=3445 by decide +kernel] at lower
  rw [show firstHeadScore 1374=3449 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3445≤k := lower.trans starts
  have beforeEnd : k<3457 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1372 1374
    Rebate800OrdinaryScanReads1370To1372.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1372To1374

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1374To1376

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1375

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18371,.truncation 4⟩, ⟨25179,.truncation 2⟩, ⟨25180,.quadratic (2843327957291493)⟩, ⟨25181,.quadratic (2843250146868106)⟩, ⟨25182,.quadratic (2843219486052269)⟩, ⟨25183,.quadratic (2843144847641192)⟩, ⟨25184,.quadratic (2843067335495462)⟩, ⟨25185,.quadratic (2842989896891757)⟩, ⟨25186,.quadratic (2842958688358670)⟩, ⟨25187,.quadratic (2842884426884588)⟩, ⟨25188,.quadratic (2842808344505001)⟩, ⟨25189,.quadratic (2842731278362334)⟩, ⟨25190,.quadratic (2842701408925665)⟩, ⟨25191,.quadratic (2842627337142612)⟩, ⟨25192,.quadratic (2842590554913870)⟩, ⟨25193,.quadratic (2842513403295068)⟩, ⟨25194,.quadratic (2842482110533199)⟩, ⟨25195,.quadratic (2842409630080282)⟩, ⟨25196,.quadratic (2842333835777380)⟩, ⟨25197,.quadratic (2842257057684190)⟩, ⟨25198,.quadratic (2842227702069472)⟩, ⟨25199,.quadratic (2842154104946988)⟩, ⟨25200,.quadratic (2842078684927283)⟩, ⟨25201,.quadratic (2842002281097995)⟩, ⟨25202,.quadratic (2841971783856156)⟩, ⟨25203,.quadratic (2841899875230397)⟩, ⟨25204,.quadratic (2841863908712619)⟩, ⟨25205,.quadratic (2841787420152556)⟩, ⟨25206,.quadratic (2841757986897912)⟩, ⟨25207,.quadratic (2841686180903348)⟩, ⟨25208,.quadratic (2841611052018856)⟩, ⟨25209,.quadratic (2841534939443838)⟩, ⟨25210,.quadratic (2841504952390182)⟩, ⟨25211,.quadratic (2841433536725967)⟩, ⟨25212,.quadratic (2841359852150288)⟩, ⟨25213,.quadratic (2841284115776877)⟩, ⟨25214,.quadratic (2841255483724426)⟩, ⟨25215,.quadratic (2841184265657729)⟩, ⟨25216,.quadratic (2841148053675828)⟩, ⟨25217,.quadratic (2841072233891103)⟩, ⟨25218,.quadratic (2841042166585112)⟩, ⟨25219,.quadratic (2840972550776826)⟩, ⟨25220,.quadratic (2840899164556126)⟩, ⟨25221,.quadratic (2840823722971976)⟩, ⟨25222,.quadratic (2840795604282134)⟩, ⟨25223,.quadratic (2840724881775255)⟩, ⟨25224,.quadratic (2840651875689280)⟩, ⟨25225,.quadratic (2840576813379976)⟩, ⟨25226,.quadratic (2840547547773915)⟩, ⟨25227,.quadratic (2840478522371959)⟩, ⟨25228,.quadratic (2840443142498886)⟩, ⟨25229,.quadratic (2840367997074278)⟩, ⟨25230,.quadratic (2840339797020708)⟩, ⟨25231,.quadratic (2840270881933815)⟩, ⟨25232,.quadratic (2840198176818562)⟩, ⟨25233,.quadratic (2840123412439394)⟩, ⟨25234,.quadratic (2840094654523898)⟩, ⟨25235,.quadratic (2840026133448268)⟩, ⟨25236,.quadratic (2839954888691550)⟩, ⟨25237,.quadratic (2839880506302362)⟩, ⟨25238,.quadratic (2839853123235226)⟩, ⟨25239,.quadratic (2839784806395931)⟩, ⟨25240,.quadratic (2839749190140331)⟩, ⟨25241,.quadratic (2839674727047069)⟩, ⟨25242,.quadratic (2839645900511363)⟩, ⟨25243,.quadratic (2839579193318364)⟩, ⟨25244,.quadratic (2839508257055016)⟩, ⟨25245,.quadratic (2839434177271363)⟩, ⟨25246,.quadratic (2839407318606760)⟩, ⟨25247,.quadratic (2839339497884660)⟩, ⟨25248,.quadratic (2839268947593205)⟩, ⟨25249,.quadratic (2839195251961710)⟩, ⟨25250,.quadratic (2839167240192064)⟩, ⟨25251,.quadratic (2839101137857443)⟩, ⟨25252,.quadratic (2839066371084130)⟩, ⟨25253,.quadratic (2838992594641185)⟩, ⟨25254,.quadratic (2838965660259416)⟩, ⟨25255,.quadratic (2838899675726635)⟩, ⟨25256,.quadratic (2838829434429399)⟩, ⟨25257,.quadratic (2838756043798194)⟩, ⟨25258,.quadratic (2838728544235145)⟩, ⟨25259,.quadratic (2838662952370410)⟩, ⟨25260,.quadratic (2838594187000160)⟩, ⟨25261,.quadratic (2838521183223697)⟩, ⟨25262,.quadratic (2838495074303033)⟩, ⟨25263,.quadratic (2838429695209330)⟩, ⟨25264,.quadratic (2838394699874134)⟩, ⟨25265,.quadratic (2838321616895352)⟩, ⟨25266,.quadratic (2838294042630759)⟩, ⟨25267,.quadratic (2838230299119177)⟩, ⟨25268,.quadratic (2838161850992929)⟩, ⟨25269,.quadratic (2838089156441118)⟩, ⟨25270,.quadratic (2838063570413379)⟩, ⟨25271,.quadratic (2837998708958716)⟩, ⟨25272,.quadratic (2837930652323526)⟩, ⟨25273,.quadratic (2837858347347816)⟩, ⟨25274,.quadratic (2837831597562492)⟩, ⟨25275,.quadratic (2837768470146575)⟩, ⟨25276,.quadratic (2837734339570398)⟩, ⟨30485,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21824,.truncation 3⟩, ⟨27832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18371,.truncation 4⟩, ⟨23995,.truncation 2⟩, ⟨25179,.neighbor⟩, ⟨25277,.truncation 2⟩, ⟨31285,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20728,.truncation 3⟩, ⟨20731,.neighbor⟩, ⟨20732,.truncation 3⟩, ⟨20733,.neighbor⟩, ⟨20734,.truncation 3⟩, ⟨21824,.neighbor⟩, ⟨27444,.truncation 1⟩, ⟨27832,.neighbor⟩, ⟨28632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18370,.truncation 4⟩, ⟨23995,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32085,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20722,.truncation 3⟩, ⟨21824,.neighbor⟩, ⟨27444,.truncation 1⟩, ⟨28632,.neighbor⟩, ⟨28728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18369,.truncation 4⟩, ⟨23995,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32885,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20665,.truncation 3⟩, ⟨20666,.neighbor⟩, ⟨20668,.truncation 3⟩, ⟨20669,.neighbor⟩, ⟨20672,.truncation 3⟩, ⟨21824,.neighbor⟩, ⟨27444,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1375

namespace Stage1376

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18353,.truncation 4⟩, ⟨25167,.truncation 2⟩, ⟨25168,.quadratic (2843994631829354)⟩, ⟨25169,.quadratic (2843916717423333)⟩, ⟨25170,.quadratic (2843885770946310)⟩, ⟨25171,.quadratic (2843811009940585)⟩, ⟨25172,.quadratic (2843733394688393)⟩, ⟨25173,.quadratic (2843655851065662)⟩, ⟨25174,.quadratic (2843625828081003)⟩, ⟨25175,.quadratic (2843549974221571)⟩, ⟨25176,.quadratic (2843473784209908)⟩, ⟨25177,.quadratic (2843396611902055)⟩, ⟨25178,.quadratic (2843366446198321)⟩, ⟨25179,.quadratic (2843292264896280)⟩, ⟨25180,.quadratic (2843256283119319)⟩, ⟨25181,.quadratic (2843179024935312)⟩, ⟨25182,.quadratic (2843148915985503)⟩, ⟨25183,.quadratic (2843074830258441)⟩, ⟨25184,.quadratic (2842998927024957)⟩, ⟨25185,.quadratic (2842922041040214)⟩, ⟨25186,.quadratic (2842892383346241)⟩, ⟨25187,.quadratic (2842818675561185)⟩, ⟨25188,.quadratic (2842743145000396)⟩, ⟨25189,.quadratic (2842666632106289)⟩, ⟨25190,.quadratic (2842637315687516)⟩, ⟨25191,.quadratic (2842563797890139)⟩, ⟨25192,.quadratic (2842528629058032)⟩, ⟨25193,.quadratic (2842452031493243)⟩, ⟨25194,.quadratic (2842422299788577)⟩, ⟨25195,.quadratic (2842350374705394)⟩, ⟨25196,.quadratic (2842275133941681)⟩, ⟨25197,.quadratic (2842198910979743)⟩, ⟨25198,.quadratic (2842170110319275)⟩, ⟨25199,.quadratic (2842097069072400)⟩, ⟨25200,.quadratic (2842023267224185)⟩, ⟨25201,.quadratic (2841947419699274)⟩, ⟨25202,.quadratic (2841918483570776)⟩, ⟨25203,.quadratic (2841847132126392)⟩, ⟨25204,.quadratic (2841811721347337)⟩, ⟨25205,.quadratic (2841735789851415)⟩, ⟨25206,.quadratic (2841706913008061)⟩, ⟨25207,.quadratic (2841635665079929)⟩, ⟨25208,.quadratic (2841562159659594)⟩, ⟨25209,.quadratic (2841486604967310)⟩, ⟨25210,.quadratic (2841458187562420)⟩, ⟨25211,.quadratic (2841387331432110)⟩, ⟨25212,.quadratic (2841314205131213)⟩, ⟨25213,.quadratic (2841239028039906)⟩, ⟨25214,.quadratic (2841210954679372)⟩, ⟨25215,.quadratic (2841140296420000)⟩, ⟨25216,.quadratic (2841105713218463)⟩, ⟨25217,.quadratic (2841030453932026)⟩, ⟨25218,.quadratic (2841001955877303)⟩, ⟨25219,.quadratic (2840932901124015)⟩, ⟨25220,.quadratic (2840860074894112)⟩, ⟨25221,.quadratic (2840785194938881)⟩, ⟨25222,.quadratic (2840757636699135)⟩, ⟨25223,.quadratic (2840687476060014)⟩, ⟨25224,.quadratic (2840616104356066)⟩, ⟨25225,.quadratic (2840541605083611)⟩, ⟨25226,.quadratic (2840513912998659)⟩, ⟨25227,.quadratic (2840445451462031)⟩, ⟨25228,.quadratic (2840410634207669)⟩, ⟨25229,.quadratic (2840336053421419)⟩, ⟨25230,.quadratic (2840308417164681)⟩, ⟨25231,.quadratic (2840240066572734)⟩, ⟨25232,.quadratic (2840169001184579)⟩, ⟨25233,.quadratic (2840094802947827)⟩, ⟨25234,.quadratic (2840067629835167)⟩, ⟨25235,.quadratic (2839999674607743)⟩, ⟨25236,.quadratic (2839928993979932)⟩, ⟨25237,.quadratic (2839855178728156)⟩, ⟨25238,.quadratic (2839828361152097)⟩, ⟨25239,.quadratic (2839760610339456)⟩, ⟨25240,.quadratic (2839726638518740)⟩, ⟨25241,.quadratic (2839652742974994)⟩, ⟨25242,.quadratic (2839625502940168)⟩, ⟨25243,.quadratic (2839559362742873)⟩, ⟨25244,.quadratic (2839488991904971)⟩, ⟨25245,.quadratic (2839415480200977)⟩, ⟨25246,.quadratic (2839389188415459)⟩, ⟨25247,.quadratic (2839321935058618)⟩, ⟨25248,.quadratic (2839253033721134)⟩, ⟨25249,.quadratic (2839179907629621)⟩, ⟨25250,.quadratic (2839153490389526)⟩, ⟨25251,.quadratic (2839087956486578)⟩, ⟨25252,.quadratic (2839053756819694)⟩, ⟨25253,.quadratic (2838980550843954)⟩, ⟨25254,.quadratic (2838954184508310)⟩, ⟨25255,.quadratic (2838888769226919)⟩, ⟨25256,.quadratic (2838820182785980)⟩, ⟨25257,.quadratic (2838747363976842)⟩, ⟨25258,.quadratic (2838721462780436)⟩, ⟨25259,.quadratic (2838656442029455)⟩, ⟨25260,.quadratic (2838588245961433)⟩, ⟨25261,.quadratic (2838515814952812)⟩, ⟨25262,.quadratic (2838490276389653)⟩, ⟨25263,.quadratic (2838425469463040)⟩, ⟨25264,.quadratic (2838392134499270)⟩, ⟨25265,.quadratic (2838319625662900)⟩, ⟨25266,.quadratic (2838293652999991)⟩, ⟨30481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21811,.truncation 3⟩, ⟨27824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18352,.truncation 4⟩, ⟨23983,.truncation 2⟩, ⟨25167,.neighbor⟩, ⟨25267,.truncation 2⟩, ⟨31281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20720,.truncation 3⟩, ⟨21811,.neighbor⟩, ⟨27436,.truncation 1⟩, ⟨27824,.neighbor⟩, ⟨28624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18352,.truncation 4⟩, ⟨23983,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20706,.truncation 3⟩, ⟨21811,.neighbor⟩, ⟨27436,.truncation 1⟩, ⟨28624,.neighbor⟩, ⟨28722,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18351,.truncation 4⟩, ⟨23983,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20656,.truncation 3⟩, ⟨21811,.neighbor⟩, ⟨27436,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1376

private def plans : List Plan := [⟨Stage1375.overrides,Stage1375.pieces⟩, ⟨Stage1376.overrides,Stage1376.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1376 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3453 (ordinaryHeadBands% 3453,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1374 Rebate800OrdinaryScanReads1372To1374.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1374<headSlot k) (high : headSlot k≤1376) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1375 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1376 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1375=3453 by decide +kernel] at lower
  rw [show firstHeadScore 1376=3457 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3453≤k := lower.trans starts
  have beforeEnd : k<3465 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1374 1376
    Rebate800OrdinaryScanReads1372To1374.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1374To1376

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1376To1378

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1377

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18337,.truncation 4⟩, ⟨25155,.truncation 2⟩, ⟨25156,.quadratic (2844660449476941)⟩, ⟨25157,.quadratic (2844582431251918)⟩, ⟨25158,.quadratic (2844552655963460)⟩, ⟨25159,.quadratic (2844476312301164)⟩, ⟨25160,.quadratic (2844398594498202)⟩, ⟨25161,.quadratic (2844320945668359)⟩, ⟨25162,.quadratic (2844290632638610)⟩, ⟨25163,.quadratic (2844214660247786)⟩, ⟨25164,.quadratic (2844138362564399)⟩, ⟨25165,.quadratic (2844061083789193)⟩, ⟨25166,.quadratic (2844032097509092)⟩, ⟨25167,.quadratic (2843956315175453)⟩, ⟨25168,.quadratic (2843921130394630)⟩, ⟨25169,.quadratic (2843843766924302)⟩, ⟨25170,.quadratic (2843813370961423)⟩, ⟨25171,.quadratic (2843739160957268)⟩, ⟨25172,.quadratic (2843663149515452)⟩, ⟨25173,.quadratic (2843586157392714)⟩, ⟨25174,.quadratic (2843557680472975)⟩, ⟨25175,.quadratic (2843482378960631)⟩, ⟨25176,.quadratic (2843406739488791)⟩, ⟨25177,.quadratic (2843330119083712)⟩, ⟨25178,.quadratic (2843300505129355)⟩, ⟨25179,.quadratic (2843226876351672)⟩, ⟨25180,.quadratic (2843192502116231)⟩, ⟨25181,.quadratic (2843115796363460)⟩, ⟨25182,.quadratic (2843087237122810)⟩, ⟨25183,.quadratic (2843013704968727)⟩, ⟨25184,.quadratic (2842938353629614)⟩, ⟨25185,.quadratic (2842862021083651)⟩, ⟨25186,.quadratic (2842832916709170)⟩, ⟨25187,.quadratic (2842759763137782)⟩, ⟨25188,.quadratic (2842685844979155)⟩, ⟨25189,.quadratic (2842609886463110)⟩, ⟨25190,.quadratic (2842582130059831)⟩, ⟨25191,.quadratic (2842509167844595)⟩, ⟨25192,.quadratic (2842474552920660)⟩, ⟨25193,.quadratic (2842398510810460)⟩, ⟨25194,.quadratic (2842369334193063)⟩, ⟨25195,.quadratic (2842297965239951)⟩, ⟨25196,.quadratic (2842224341756832)⟩, ⟨25197,.quadratic (2842148675102164)⟩, ⟨25198,.quadratic (2842121434469189)⟩, ⟨25199,.quadratic (2842048950815040)⟩, ⟨25200,.quadratic (2841975705127880)⟩, ⟨25201,.quadratic (2841900414869186)⟩, ⟨25202,.quadratic (2841872035379329)⟩, ⟨25203,.quadratic (2841801242289211)⟩, ⟨25204,.quadratic (2841767454238242)⟩, ⟨25205,.quadratic (2841692081220271)⟩, ⟨25206,.quadratic (2841664773433668)⟩, ⟨25207,.quadratic (2841594085201111)⟩, ⟨25208,.quadratic (2841521138230920)⟩, ⟨25209,.quadratic (2841446143280808)⟩, ⟨25210,.quadratic (2841418284849565)⟩, ⟨25211,.quadratic (2841347988705433)⟩, ⟨25212,.quadratic (2841276490190128)⟩, ⟨25213,.quadratic (2841201873979549)⟩, ⟨25214,.quadratic (2841175369013384)⟩, ⟨25215,.quadratic (2841105272426784)⟩, ⟨25216,.quadratic (2841071249879078)⟩, ⟨25217,.quadratic (2840996552899237)⟩, ⟨25218,.quadratic (2840968616019886)⟩, ⟨25219,.quadratic (2840900124058668)⟩, ⟨25220,.quadratic (2840828931582661)⟩, ⟨25221,.quadratic (2840754615632082)⟩, ⟨25222,.quadratic (2840728630803178)⟩, ⟨25223,.quadratic (2840659034432585)⟩, ⟨25224,.quadratic (2840588225572431)⟩, ⟨25225,.quadratic (2840514291660524)⟩, ⟨25226,.quadratic (2840487163898927)⟩, ⟨25227,.quadratic (2840419267099768)⟩, ⟨25228,.quadratic (2840386088407327)⟩, ⟨25229,.quadratic (2840312073942503)⟩, ⟨25230,.quadratic (2840286021069351)⟩, ⟨25231,.quadratic (2840218236213793)⟩, ⟨25232,.quadratic (2840147734862600)⟩, ⟨25233,.quadratic (2840074103585241)⟩, ⟨25234,.quadratic (2840047495651972)⟩, ⟨25235,.quadratic (2839980106397677)⟩, ⟨25236,.quadratic (2839911068872690)⟩, ⟨25237,.quadratic (2839837821117250)⟩, ⟨25238,.quadratic (2839812588700812)⟩, ⟨25239,.quadratic (2839745405024847)⟩, ⟨25240,.quadratic (2839711998685481)⟩, ⟨25241,.quadratic (2839638671394214)⟩, ⟨25242,.quadratic (2839611998220880)⟩, ⟨25243,.quadratic (2839546425412793)⟩, ⟨25244,.quadratic (2839477702714060)⟩, ⟨25245,.quadratic (2839404761018220)⟩, ⟨25246,.quadratic (2839380062728474)⟩, ⟨25247,.quadratic (2839313378313928)⟩, ⟨25248,.quadratic (2839245044603877)⟩, ⟨25249,.quadratic (2839172489539342)⟩, ⟨25250,.quadratic (2839146640593866)⟩, ⟨25251,.quadratic (2839081676655986)⟩, ⟨25252,.quadratic (2839049130817295)⟩, ⟨25253,.quadratic (2838976497160880)⟩, ⟨25254,.quadratic (2838951728632322)⟩, ⟨25255,.quadratic (2838886885242346)⟩, ⟨25256,.quadratic (2838818868394913)⟩, ⟨25257,.quadratic (2838746622879159)⟩, ⟨25258,.quadratic (2838721292479048)⟩, ⟨30477,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21798,.truncation 3⟩, ⟨27816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18336,.truncation 4⟩, ⟨23971,.truncation 2⟩, ⟨25155,.neighbor⟩, ⟨25258,.truncation 2⟩, ⟨31277,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20704,.truncation 3⟩, ⟨21798,.neighbor⟩, ⟨27428,.truncation 1⟩, ⟨27816,.neighbor⟩, ⟨28616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18335,.truncation 4⟩, ⟨23971,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32077,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20690,.truncation 3⟩, ⟨21798,.neighbor⟩, ⟨27428,.truncation 1⟩, ⟨28616,.neighbor⟩, ⟨28715,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18334,.truncation 4⟩, ⟨23971,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32877,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20640,.truncation 3⟩, ⟨21798,.neighbor⟩, ⟨27428,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1377

namespace Stage1378

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18318,.truncation 4⟩, ⟨25143,.truncation 2⟩, ⟨25144,.quadratic (2845325407534581)⟩, ⟨25145,.quadratic (2845247285475669)⟩, ⟨25146,.quadratic (2845217211579306)⟩, ⟨25147,.quadratic (2845140758150026)⟩, ⟨25148,.quadratic (2845062938338410)⟩, ⟨25149,.quadratic (2844985184929702)⟩, ⟨25150,.quadratic (2844956029512771)⟩, ⟨25151,.quadratic (2844878487566189)⟩, ⟨25152,.quadratic (2844802082201986)⟩, ⟨25153,.quadratic (2844724698054253)⟩, ⟨25154,.quadratic (2844695409636341)⟩, ⟨25155,.quadratic (2844619519644980)⟩, ⟨25156,.quadratic (2844585129337188)⟩, ⟨25157,.quadratic (2844507660627263)⟩, ⟨25158,.quadratic (2844478434632565)⟩, ⟨25159,.quadratic (2844402640818527)⟩, ⟨25160,.quadratic (2844326521514101)⟩, ⟨25161,.quadratic (2844249422808226)⟩, ⟨25162,.quadratic (2844220649683737)⟩, ⟨25163,.quadratic (2844145227900723)⟩, ⟨25164,.quadratic (2844069479701012)⟩, ⟨25165,.quadratic (2843992751708498)⟩, ⟨25166,.quadratic (2843964315762436)⟩, ⟨25167,.quadratic (2843889084382034)⟩, ⟨25168,.quadratic (2843855501984982)⟩, ⟨25169,.quadratic (2843778689682483)⟩, ⟨25170,.quadratic (2843749838528667)⟩, ⟨25171,.quadratic (2843676180715427)⟩, ⟨25172,.quadratic (2843600719670165)⟩, ⟨25173,.quadratic (2843524279266640)⟩, ⟨25174,.quadratic (2843496354124840)⟩, ⟨25175,.quadratic (2843421605025341)⟩, ⟨25176,.quadratic (2843347571960327)⟩, ⟨25177,.quadratic (2843271504180163)⟩, ⟨25178,.quadratic (2843243439093612)⟩, ⟨25179,.quadratic (2843170364119784)⟩, ⟨25180,.quadratic (2843136542014431)⟩, ⟨25181,.quadratic (2843060390027257)⟩, ⟨25182,.quadratic (2843032384232473)⟩, ⟨25183,.quadratic (2842959406508064)⟩, ⟨25184,.quadratic (2842885666725521)⟩, ⟨25185,.quadratic (2842809888883938)⟩, ⟨25186,.quadratic (2842782343505826)⟩, ⟨25187,.quadratic (2842709745773718)⟩, ⟨25188,.quadratic (2842636381865444)⟩, ⟨25189,.quadratic (2842560978810523)⟩, ⟨25190,.quadratic (2842533777574925)⟩, ⟨25191,.quadratic (2842461371904240)⟩, ⟨25192,.quadratic (2842428373465493)⟩, ⟨25193,.quadratic (2842352887868122)⟩, ⟨25194,.quadratic (2842325270354918)⟩, ⟨25195,.quadratic (2842254459285026)⟩, ⟨25196,.quadratic (2842181392463162)⟩, ⟨25197,.quadratic (2842106283672151)⟩, ⟨25198,.quadratic (2842079600259166)⟩, ⟨25199,.quadratic (2842007675124791)⟩, ⟨25200,.quadratic (2841936051120351)⟩, ⟨25201,.quadratic (2841861319802313)⟩, ⟨25202,.quadratic (2841834508492064)⟩, ⟨25203,.quadratic (2841764275278968)⟩, ⟨25204,.quadratic (2841731045923906)⟩, ⟨25205,.quadratic (2841656233033429)⟩, ⟨25206,.quadratic (2841629484534506)⟩, ⟨25207,.quadratic (2841559356908787)⟩, ⟨25208,.quadratic (2841488037161792)⟩, ⟨25209,.quadratic (2841413603772384)⟩, ⟨25210,.quadratic (2841387313303969)⟩, ⟨25211,.quadratic (2841317579757890)⟩, ⟨25212,.quadratic (2841246642511662)⟩, ⟨25213,.quadratic (2841172589577021)⟩, ⟨25214,.quadratic (2841146646847515)⟩, ⟨25215,.quadratic (2841077113459110)⟩, ⟨25216,.quadratic (2841044723661910)⟩, ⟨25217,.quadratic (2840970591410702)⟩, ⟨25218,.quadratic (2840944227310018)⟩, ⟨25219,.quadratic (2840876299862549)⟩, ⟨25220,.quadratic (2840805670313551)⟩, ⟨25221,.quadratic (2840731919905756)⟩, ⟨25222,.quadratic (2840706499164693)⟩, ⟨25223,.quadratic (2840637467423922)⟩, ⟨25224,.quadratic (2840568295802245)⟩, ⟨25225,.quadratic (2840494928037929)⟩, ⟨25226,.quadratic (2840469382182370)⟩, ⟨25227,.quadratic (2840402051069646)⟩, ⟨25228,.quadratic (2840369436335006)⟩, ⟨25229,.quadratic (2840295988780212)⟩, ⟨25230,.quadratic (2840270500929892)⟩, ⟨25231,.quadratic (2840203282192123)⟩, ⟨25232,.quadratic (2840134422764212)⟩, ⟨25233,.quadratic (2840061359159218)⟩, ⟨25234,.quadratic (2840036335200986)⟩, ⟨25235,.quadratic (2839969513110410)⟩, ⟨25236,.quadratic (2839901041507340)⟩, ⟨25237,.quadratic (2839828362475991)⟩, ⟨25238,.quadratic (2839803697078612)⟩, ⟨25239,.quadratic (2839737081305662)⟩, ⟨25240,.quadratic (2839705322385994)⟩, ⟨25241,.quadratic (2839632565664763)⟩, ⟨25242,.quadratic (2839607485059821)⟩, ⟨25243,.quadratic (2839542481909243)⟩, ⟨25244,.quadratic (2839474327069779)⟩, ⟨25245,.quadratic (2839401956900868)⟩, ⟨25246,.quadratic (2839377827539354)⟩, ⟨25247,.quadratic (2839311713870081)⟩, ⟨25248,.quadratic (2839245033035735)⟩, ⟨30473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21784,.truncation 3⟩, ⟨27808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18318,.truncation 4⟩, ⟨23959,.truncation 2⟩, ⟨25143,.neighbor⟩, ⟨25248,.truncation 2⟩, ⟨31273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20688,.truncation 3⟩, ⟨21785,.neighbor⟩, ⟨27420,.truncation 1⟩, ⟨27808,.neighbor⟩, ⟨28608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18317,.truncation 4⟩, ⟨23959,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20674,.truncation 3⟩, ⟨20681,.neighbor⟩, ⟨20682,.truncation 3⟩, ⟨21785,.neighbor⟩, ⟨27420,.truncation 1⟩, ⟨28608,.neighbor⟩, ⟨28711,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18317,.truncation 4⟩, ⟨23959,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20624,.truncation 3⟩, ⟨21785,.neighbor⟩, ⟨27420,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1378

private def plans : List Plan := [⟨Stage1377.overrides,Stage1377.pieces⟩, ⟨Stage1378.overrides,Stage1378.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1378 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3461 (ordinaryHeadBands% 3461,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1376 Rebate800OrdinaryScanReads1374To1376.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1376<headSlot k) (high : headSlot k≤1378) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1377 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1378 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1377=3461 by decide +kernel] at lower
  rw [show firstHeadScore 1378=3465 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3461≤k := lower.trans starts
  have beforeEnd : k<3473 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1376 1378
    Rebate800OrdinaryScanReads1374To1376.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1376To1378

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1378To1380

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1379

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18300,.truncation 4⟩, ⟨25131,.truncation 2⟩, ⟨25132,.quadratic (2845989496697877)⟩, ⟨25133,.quadratic (2845911272633141)⟩, ⟨25134,.quadratic (2845882359228430)⟩, ⟨25135,.quadratic (2845804342659518)⟩, ⟨25136,.quadratic (2845726421405025)⟩, ⟨25137,.quadratic (2845648564417726)⟩, ⟨25138,.quadratic (2845619112976662)⟩, ⟨25139,.quadratic (2845541464726565)⟩, ⟨25140,.quadratic (2845464952881342)⟩, ⟨25141,.quadratic (2845387464016814)⟩, ⟨25142,.quadratic (2845359331564188)⟩, ⟨25143,.quadratic (2845281872792361)⟩, ⟨25144,.quadratic (2845248272116541)⟩, ⟨25145,.quadratic (2845170698645332)⟩, ⟨25146,.quadratic (2845141173015341)⟩, ⟨25147,.quadratic (2845065268400684)⟩, ⟨25148,.quadratic (2844989041593883)⟩, ⟨25149,.quadratic (2844911837204415)⟩, ⟨25150,.quadratic (2844884220238862)⟩, ⟨25151,.quadratic (2844807227907171)⟩, ⟨25152,.quadratic (2844731370761111)⟩, ⟨25153,.quadratic (2844654536042436)⟩, ⟨25154,.quadratic (2844625796708204)⟩, ⟨25155,.quadratic (2844550456358571)⟩, ⟨25156,.quadratic (2844517663203648)⟩, ⟨25157,.quadratic (2844440744461607)⟩, ⟨25158,.quadratic (2844413057046405)⟩, ⟨25159,.quadratic (2844337813788208)⟩, ⟨25160,.quadratic (2844262243748488)⟩, ⟨25161,.quadratic (2844185695490457)⟩, ⟨25162,.quadratic (2844157472584226)⟩, ⟨25163,.quadratic (2844082601595870)⟩, ⟨25164,.quadratic (2844008454418853)⟩, ⟨25165,.quadratic (2843932277407686)⟩, ⟨25166,.quadratic (2843905385148902)⟩, ⟨25167,.quadratic (2843830705844361)⟩, ⟨25168,.quadratic (2843797673919439)⟩, ⟨25169,.quadratic (2843721413526062)⟩, ⟨25170,.quadratic (2843693114450544)⟩, ⟨25171,.quadratic (2843620009277648)⟩, ⟨25172,.quadratic (2843546153653139)⟩, ⟨25173,.quadratic (2843470266197222)⟩, ⟨25174,.quadratic (2843443888895925)⟩, ⟨25175,.quadratic (2843369693811890)⟩, ⟨25176,.quadratic (2843296213244520)⟩, ⟨25177,.quadratic (2843220699551954)⟩, ⟨25178,.quadratic (2843193188044185)⟩, ⟨25179,.quadratic (2843120667753685)⟩, ⟨25180,.quadratic (2843088456321342)⟩, ⟨25181,.quadratic (2843012859041460)⟩, ⟨25182,.quadratic (2842986411160268)⟩, ⟨25183,.quadratic (2842913989684714)⟩, ⟨25184,.quadratic (2842840804573319)⟩, ⟨25185,.quadratic (2842765582394844)⟩, ⟨25186,.quadratic (2842738592410998)⟩, ⟨25187,.quadratic (2842666551510083)⟩, ⟨25188,.quadratic (2842594803358018)⟩, ⟨25189,.quadratic (2842519957408576)⟩, ⟨25190,.quadratic (2842494314696006)⟩, ⟨25191,.quadratic (2842422467069883)⟩, ⟨25192,.quadratic (2842390025467037)⟩, ⟨25193,.quadratic (2842315098191255)⟩, ⟨25194,.quadratic (2842288038178307)⟩, ⟨25195,.quadratic (2842217785806258)⟩, ⟨25196,.quadratic (2842146339681072)⟩, ⟨25197,.quadratic (2842071790211771)⟩, ⟨25198,.quadratic (2842046674122826)⟩, ⟨25199,.quadratic (2841975309480706)⟩, ⟨25200,.quadratic (2841904244832381)⟩, ⟨25201,.quadratic (2841830074316904)⟩, ⟨25202,.quadratic (2841803823016316)⟩, ⟨25203,.quadratic (2841734151330088)⟩, ⟨25204,.quadratic (2841702548576701)⟩, ⟨25205,.quadratic (2841628298210599)⟩, ⟨25206,.quadratic (2841603117567187)⟩, ⟨25207,.quadratic (2841533552940316)⟩, ⟨25208,.quadratic (2841462794686273)⟩, ⟨25209,.quadratic (2841388925291429)⟩, ⟨25210,.quadratic (2841363197583392)⟩, ⟨25211,.quadratic (2841294027477144)⟩, ⟨25212,.quadratic (2841224721825344)⟩, ⟨25213,.quadratic (2841151233797350)⟩, ⟨25214,.quadratic (2841126862443199)⟩, ⟨25215,.quadratic (2841057893456771)⟩, ⟨25216,.quadratic (2841026066494755)⟩, ⟨25217,.quadratic (2840952499609345)⟩, ⟨25218,.quadratic (2840926699286497)⟩, ⟨25219,.quadratic (2840859336416128)⟩, ⟨25220,.quadratic (2840790342783779)⟩, ⟨25221,.quadratic (2840717158470983)⟩, ⟨25222,.quadratic (2840693318302032)⟩, ⟨25223,.quadratic (2840624852387913)⟩, ⟨25224,.quadratic (2840556244779910)⟩, ⟨25225,.quadratic (2840483444097564)⟩, ⟨25226,.quadratic (2840458463248066)⟩, ⟨25227,.quadratic (2840391698276884)⟩, ⟨25228,.quadratic (2840360724658582)⟩, ⟨25229,.quadratic (2840287845243077)⟩, ⟨25230,.quadratic (2840263940346828)⟩, ⟨25231,.quadratic (2840197289281529)⟩, ⟨25232,.quadratic (2840128996293820)⟩, ⟨25233,.quadratic (2840056501970529)⟩, ⟨25234,.quadratic (2840032045278409)⟩, ⟨25235,.quadratic (2839965791801124)⟩, ⟨25236,.quadratic (2839898966598413)⟩, ⟨25237,.quadratic (2839826858632009)⟩, ⟨30469,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21770,.truncation 3⟩, ⟨27800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18299,.truncation 4⟩, ⟨23947,.truncation 2⟩, ⟨25131,.neighbor⟩, ⟨25238,.truncation 2⟩, ⟨31269,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20673,.truncation 3⟩, ⟨21770,.neighbor⟩, ⟨27412,.truncation 1⟩, ⟨27800,.neighbor⟩, ⟨28600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18299,.truncation 4⟩, ⟨23947,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32069,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20665,.truncation 3⟩, ⟨20666,.neighbor⟩, ⟨20667,.truncation 3⟩, ⟨20669,.neighbor⟩, ⟨20670,.truncation 3⟩, ⟨21770,.neighbor⟩, ⟨27412,.truncation 1⟩, ⟨28600,.neighbor⟩, ⟨28705,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18299,.truncation 4⟩, ⟨23947,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32869,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20608,.truncation 3⟩, ⟨21770,.neighbor⟩, ⟨27412,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1379

namespace Stage1380

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18284,.truncation 4⟩, ⟨25119,.truncation 2⟩, ⟨25120,.quadratic (2846654160302824)⟩, ⟨25121,.quadratic (2846575836232724)⟩, ⟨25122,.quadratic (2846545180434712)⟩, ⟨25123,.quadratic (2846467059749142)⟩, ⟨25124,.quadratic (2846389037738144)⟩, ⟨25125,.quadratic (2846311078818608)⟩, ⟨25126,.quadratic (2846281335298710)⟩, ⟨25127,.quadratic (2846203581924841)⟩, ⟨25128,.quadratic (2846126963642180)⟩, ⟨25129,.quadratic (2846049371152069)⟩, ⟨25130,.quadratic (2846020936860867)⟩, ⟨25131,.quadratic (2845943372245523)⟩, ⟨25132,.quadratic (2845910556977719)⟩, ⟨25133,.quadratic (2845832879992528)⟩, ⟨25134,.quadratic (2845804513594159)⟩, ⟨25135,.quadratic (2845727044730240)⟩, ⟨25136,.quadratic (2845650711347289)⟩, ⟨25137,.quadratic (2845573402312553)⟩, ⟨25138,.quadratic (2845545480637905)⟩, ⟨25139,.quadratic (2845468380887933)⟩, ⟨25140,.quadratic (2845392416239068)⟩, ⟨25141,.quadratic (2845315475689667)⟩, ⟨25142,.quadratic (2845287891247914)⟩, ⟨25143,.quadratic (2845210981004651)⟩, ⟨25144,.quadratic (2845178971906068)⟩, ⟨25145,.quadratic (2845101947368199)⟩, ⟨25146,.quadratic (2845073958839001)⟩, ⟨25147,.quadratic (2844998603632738)⟩, ⟨25148,.quadratic (2844922924910032)⟩, ⟨25149,.quadratic (2844846269793861)⟩, ⟨25150,.quadratic (2844819201729421)⟩, ⟨25151,.quadratic (2844742758988055)⟩, ⟨25152,.quadratic (2844668497567976)⟩, ⟨25153,.quadratic (2844592212483307)⟩, ⟨25154,.quadratic (2844565010473147)⟩, ⟨25155,.quadratic (2844490220520767)⟩, ⟨25156,.quadratic (2844457976484493)⟩, ⟨25157,.quadratic (2844381608004423)⟩, ⟨25158,.quadratic (2844354470832795)⟩, ⟨25159,.quadratic (2844279778255439)⟩, ⟨25160,.quadratic (2844205808102066)⟩, ⟨25161,.quadratic (2844129811015102)⟩, ⟨25162,.quadratic (2844103130951759)⟩, ⟨25163,.quadratic (2844028812265997)⟩, ⟨25164,.quadratic (2843955215792411)⟩, ⟨25165,.quadratic (2843879591012378)⟩, ⟨25166,.quadratic (2843853250953784)⟩, ⟨25167,.quadratic (2843779124501232)⟩, ⟨25168,.quadratic (2843747697148920)⟩, ⟨25169,.quadratic (2843671990024637)⟩, ⟨25170,.quadratic (2843645237775337)⟩, ⟨25171,.quadratic (2843572686870798)⟩, ⟨25172,.quadratic (2843499384081033)⟩, ⟨25173,.quadratic (2843424050715418)⟩, ⟨25174,.quadratic (2843398227069420)⟩, ⟨25175,.quadratic (2843324587077961)⟩, ⟨25176,.quadratic (2843252716384987)⟩, ⟨25177,.quadratic (2843177757601590)⟩, ⟨25178,.quadratic (2843151803076991)⟩, ⟨25179,.quadratic (2843079839320854)⟩, ⟨25180,.quadratic (2843048183054189)⟩, ⟨25181,.quadratic (2842973142028968)⟩, ⟨25182,.quadratic (2842947250117224)⟩, ⟨25183,.quadratic (2842875385634299)⟩, ⟨25184,.quadratic (2842803815231606)⟩, ⟨25185,.quadratic (2842729150615530)⟩, ⟨25186,.quadratic (2842703718279151)⟩, ⟨25187,.quadratic (2842632235600276)⟩, ⟨25188,.quadratic (2842561044525825)⟩, ⟨25189,.quadratic (2842486757278147)⟩, ⟨25190,.quadratic (2842461672375364)⟩, ⟨25191,.quadratic (2842390384061725)⟩, ⟨25192,.quadratic (2842359562589396)⟩, ⟨25193,.quadratic (2842285195309149)⟩, ⟨25194,.quadratic (2842259702177902)⟩, ⟨25195,.quadratic (2842190011215406)⟩, ⟨25196,.quadratic (2842119125054956)⟩, ⟨25197,.quadratic (2842045137349845)⟩, ⟨25198,.quadratic (2842020582323420)⟩, ⟨25199,.quadratic (2841949779608266)⟩, ⟨25200,.quadratic (2841880340556052)⟩, ⟨25201,.quadratic (2841806733281877)⟩, ⟨25202,.quadratic (2841782049199001)⟩, ⟨25203,.quadratic (2841712940752292)⟩, ⟨25204,.quadratic (2841681899571173)⟩, ⟨25205,.quadratic (2841608213377180)⟩, ⟨25206,.quadratic (2841583595256131)⟩, ⟨25207,.quadratic (2841514593957805)⟩, ⟨25208,.quadratic (2841445465973832)⟩, ⟨25209,.quadratic (2841372161308973)⟩, ⟨25210,.quadratic (2841348003505169)⟩, ⟨25211,.quadratic (2841279397748030)⟩, ⟨25212,.quadratic (2841210654849043)⟩, ⟨25213,.quadratic (2841137732134640)⟩, ⟨25214,.quadratic (2841113924399042)⟩, ⟨25215,.quadratic (2841045520130073)⟩, ⟨25216,.quadratic (2841015327904023)⟩, ⟨25217,.quadratic (2840942327285377)⟩, ⟨25218,.quadratic (2840918106346539)⟩, ⟨25219,.quadratic (2840851309326089)⟩, ⟨25220,.quadratic (2840782880142885)⟩, ⟨25221,.quadratic (2840710263377960)⟩, ⟨25222,.quadratic (2840686988369014)⟩, ⟨25223,.quadratic (2840619089104699)⟩, ⟨25224,.quadratic (2840552121889857)⟩, ⟨25225,.quadratic (2840479889903001)⟩, ⟨25226,.quadratic (2840456491082203)⟩, ⟨25227,.quadratic (2840390294491556)⟩, ⟨25228,.quadratic (2840359887540287)⟩, ⟨25229,.quadratic (2840287577900983)⟩, ⟨30465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21758,.truncation 3⟩, ⟨27792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18283,.truncation 4⟩, ⟨23935,.truncation 2⟩, ⟨25119,.neighbor⟩, ⟨25230,.truncation 2⟩, ⟨31265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20657,.truncation 3⟩, ⟨21758,.neighbor⟩, ⟨27404,.truncation 1⟩, ⟨27792,.neighbor⟩, ⟨28592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18282,.truncation 4⟩, ⟨23935,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20648,.truncation 3⟩, ⟨20649,.neighbor⟩, ⟨20652,.truncation 3⟩, ⟨20654,.neighbor⟩, ⟨20655,.truncation 3⟩, ⟨21758,.neighbor⟩, ⟨27404,.truncation 1⟩, ⟨28592,.neighbor⟩, ⟨28699,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18282,.truncation 4⟩, ⟨23935,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20592,.truncation 3⟩, ⟨21758,.neighbor⟩, ⟨27404,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1380

private def plans : List Plan := [⟨Stage1379.overrides,Stage1379.pieces⟩, ⟨Stage1380.overrides,Stage1380.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1380 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3469 (ordinaryHeadBands% 3469,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1378 Rebate800OrdinaryScanReads1376To1378.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1378<headSlot k) (high : headSlot k≤1380) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1379 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1380 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1379=3469 by decide +kernel] at lower
  rw [show firstHeadScore 1380=3473 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3469≤k := lower.trans starts
  have beforeEnd : k<3481 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1378 1380
    Rebate800OrdinaryScanReads1376To1378.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1378To1380

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1380To1382

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1381

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18266,.truncation 4⟩, ⟨25107,.truncation 2⟩, ⟨25108,.quadratic (2847317953542081)⟩, ⟨25109,.quadratic (2847239530304156)⟩, ⟨25110,.quadratic (2847207141124241)⟩, ⟨25111,.quadratic (2847128917496270)⟩, ⟨25112,.quadratic (2847052237617696)⟩, ⟨25113,.quadratic (2846974177899671)⟩, ⟨25114,.quadratic (2846942696484682)⟩, ⟨25115,.quadratic (2846864838596005)⟩, ⟨25116,.quadratic (2846789558530523)⟩, ⟨25117,.quadratic (2846711864029732)⟩, ⟨25118,.quadratic (2846681681851059)⟩, ⟨25119,.quadratic (2846604012295828)⟩, ⟨25120,.quadratic (2846573425153646)⟩, ⟨25121,.quadratic (2846495646427833)⟩, ⟨25122,.quadratic (2846465535862808)⟩, ⟨25123,.quadratic (2846387961570154)⟩, ⟨25124,.quadratic (2846311521719428)⟩, ⟨25125,.quadratic (2846234109176025)⟩, ⟨25126,.quadratic (2846205890240352)⟩, ⟨25127,.quadratic (2846128684331024)⟩, ⟨25128,.quadratic (2846052612350655)⟩, ⟨25129,.quadratic (2845975567018624)⟩, ⟨25130,.quadratic (2845947679697028)⟩, ⟨25131,.quadratic (2845870662545318)⟩, ⟨25132,.quadratic (2845839433567267)⟩, ⟨25133,.quadratic (2845762304262684)⟩, ⟨25134,.quadratic (2845735466245031)⟩, ⟨25135,.quadratic (2845658545595498)⟩, ⟨25136,.quadratic (2845582759186809)⟩, ⟨25137,.quadratic (2845505998381680)⟩, ⟨25138,.quadratic (2845478624508783)⟩, ⟨25139,.quadratic (2845402073081897)⟩, ⟨25140,.quadratic (2845327698674399)⟩, ⟨25141,.quadratic (2845251306902670)⟩, ⟨25142,.quadratic (2845225258241240)⟩, ⟨25143,.quadratic (2845148897354690)⟩, ⟨25144,.quadratic (2845117436122399)⟩, ⟨25145,.quadratic (2845040960524777)⟩, ⟨25146,.quadratic (2845013520781667)⟩, ⟨25147,.quadratic (2844938715007789)⟩, ⟨25148,.quadratic (2844864630659735)⟩, ⟨25149,.quadratic (2844788524992415)⟩, ⟨25150,.quadratic (2844762993140063)⟩, ⟨25151,.quadratic (2844687100682220)⟩, ⟨25152,.quadratic (2844613388456200)⟩, ⟨25153,.quadratic (2844537653823012)⟩, ⟨25154,.quadratic (2844511002355895)⟩, ⟨25155,.quadratic (2844436763311544)⟩, ⟨25156,.quadratic (2844406118183358)⟩, ⟨25157,.quadratic (2844330301195716)⟩, ⟨25158,.quadratic (2844304705846914)⟩, ⟨25159,.quadratic (2844230565782884)⟩, ⟨25160,.quadratic (2844157146699099)⟩, ⟨25161,.quadratic (2844081702164128)⟩, ⟨25162,.quadratic (2844055574433489)⟩, ⟨25163,.quadratic (2843981808852715)⟩, ⟨25164,.quadratic (2843909816075895)⟩, ⟨25165,.quadratic (2843834744567688)⟩, ⟨25166,.quadratic (2843809950267161)⟩, ⟨25167,.quadratic (2843736378491032)⟩, ⟨25168,.quadratic (2843705504392649)⟩, ⟨25169,.quadratic (2843630351560286)⟩, ⟨25170,.quadratic (2843604153192419)⟩, ⟨25171,.quadratic (2843532157665823)⟩, ⟨25172,.quadratic (2843460464028109)⟩, ⟨25173,.quadratic (2843385686162017)⟩, ⟨25174,.quadratic (2843361418919122)⟩, ⟨25175,.quadratic (2843288335622686)⟩, ⟨25176,.quadratic (2843217020269188)⟩, ⟨25177,.quadratic (2843142618196473)⟩, ⟨25178,.quadratic (2843117219919875)⟩, ⟨25179,.quadratic (2843045813333921)⟩, ⟨25180,.quadratic (2843015770798464)⟩, ⟨25181,.quadratic (2842941287715103)⟩, ⟨25182,.quadratic (2842916952607473)⟩, ⟨25183,.quadratic (2842845646959836)⟩, ⟨25184,.quadratic (2842774634292525)⟩, ⟨25185,.quadratic (2842700529050590)⟩, ⟨25186,.quadratic (2842675655243065)⟩, ⟨25187,.quadratic (2842604732792476)⟩, ⟨25188,.quadratic (2842535161233520)⟩, ⟨25189,.quadratic (2842461434941031)⟩, ⟨25190,.quadratic (2842437916810413)⟩, ⟨25191,.quadratic (2842367190304631)⟩, ⟨25192,.quadratic (2842336929019657)⟩, ⟨25193,.quadratic (2842263124218845)⟩, ⟨25194,.quadratic (2842238192670603)⟩, ⟨25195,.quadratic (2842169063875789)⟩, ⟨25196,.quadratic (2842099802164626)⟩, ⟨25197,.quadratic (2842026377877917)⟩, ⟨25198,.quadratic (2842003388674304)⟩, ⟨25199,.quadratic (2841933149086864)⟩, ⟨25200,.quadratic (2841864271515389)⟩, ⟨25201,.quadratic (2841791228237098)⟩, ⟨25202,.quadratic (2841767106368443)⟩, ⟨25203,.quadratic (2841698561198239)⟩, ⟨25204,.quadratic (2841669148975275)⟩, ⟨25205,.quadratic (2841596027459273)⟩, ⟨25206,.quadratic (2841572977924352)⟩, ⟨25207,.quadratic (2841504541114626)⟩, ⟨25208,.quadratic (2841435975939005)⟩, ⟨25209,.quadratic (2841363236759289)⟩, ⟨25210,.quadratic (2841339642557563)⟩, ⟨25211,.quadratic (2841271601541611)⟩, ⟨25212,.quadratic (2841204492579642)⟩, ⟨25213,.quadratic (2841132136597147)⟩, ⟨25214,.quadratic (2841109907230477)⟩, ⟨25215,.quadratic (2841042069318363)⟩, ⟨25216,.quadratic (2841012442057372)⟩, ⟨25217,.quadratic (2840940009541399)⟩, ⟨25218,.quadratic (2840916354009141)⟩, ⟨25219,.quadratic (2840850124345273)⟩, ⟨30461,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21744,.truncation 3⟩, ⟨27784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18265,.truncation 4⟩, ⟨23923,.truncation 2⟩, ⟨25107,.neighbor⟩, ⟨25219,.truncation 2⟩, ⟨31261,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20641,.truncation 3⟩, ⟨21744,.neighbor⟩, ⟨27396,.truncation 1⟩, ⟨27784,.neighbor⟩, ⟨28584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18265,.truncation 4⟩, ⟨23923,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32061,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20640,.truncation 3⟩, ⟨21744,.neighbor⟩, ⟨27396,.truncation 1⟩, ⟨28584,.neighbor⟩, ⟨28694,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18265,.truncation 4⟩, ⟨23923,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32861,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20576,.truncation 3⟩, ⟨21744,.neighbor⟩, ⟨27396,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1381

namespace Stage1382

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18247,.truncation 4⟩, ⟨25095,.truncation 2⟩, ⟨25096,.quadratic (2847980886059408)⟩, ⟨25097,.quadratic (2847902364230793)⟩, ⟨25098,.quadratic (2847868252638047)⟩, ⟨25099,.quadratic (2847789926313360)⟩, ⟨25100,.quadratic (2847714576895654)⟩, ⟨25101,.quadratic (2847636417093011)⟩, ⟨25102,.quadratic (2847603208000201)⟩, ⟨25103,.quadratic (2847525245871425)⟩, ⟨25104,.quadratic (2847451292881968)⟩, ⟨25105,.quadratic (2847373496689715)⟩, ⟨25106,.quadratic (2847341575879810)⟩, ⟨25107,.quadratic (2847263802128786)⟩, ⟨25108,.quadratic (2847235429337922)⟩, ⟨25109,.quadratic (2847157549775456)⟩, ⟨25110,.quadratic (2847125704280293)⟩, ⟨25111,.quadratic (2847048025366037)⟩, ⟨25112,.quadratic (2846972921739346)⟩, ⟨25113,.quadratic (2846895406658987)⟩, ⟨25114,.quadratic (2846865447097416)⟩, ⟨25115,.quadratic (2846788135284271)⟩, ⟨25116,.quadratic (2846713400172771)⟩, ⟨25117,.quadratic (2846636251381091)⟩, ⟨25118,.quadratic (2846606614765950)⟩, ⟨25119,.quadratic (2846529491582417)⟩, ⟨25120,.quadratic (2846500485478142)⟩, ⟨25121,.quadratic (2846423253206675)⟩, ⟨25122,.quadratic (2846394666063974)⟩, ⟨25123,.quadratic (2846317638994541)⟩, ⟨25124,.quadratic (2846241745063669)⟩, ⟨25125,.quadratic (2846164879407196)⟩, ⟨25126,.quadratic (2846137207186950)⟩, ⟨25127,.quadratic (2846060548456670)⟩, ⟨25128,.quadratic (2845986061348835)⟩, ⟨25129,.quadratic (2845909563612196)⟩, ⟨25130,.quadratic (2845883203334416)⟩, ⟨25131,.quadratic (2845806734191742)⟩, ⟨25132,.quadratic (2845776052054378)⟩, ⟨25133,.quadratic (2845699470824068)⟩, ⟨25134,.quadratic (2845673180426509)⟩, ⟨25135,.quadratic (2845596808049085)⟩, ⟨25136,.quadratic (2845522610465161)⟩, ⟨25137,.quadratic (2845446398105255)⟩, ⟨25138,.quadratic (2845420558762207)⟩, ⟨25139,.quadratic (2845344556533899)⟩, ⟨25140,.quadratic (2845270729847530)⟩, ⟨25141,.quadratic (2845194886831473)⟩, ⟨25142,.quadratic (2845169386981639)⟩, ⟨25143,.quadratic (2845093575414482)⟩, ⟨25144,.quadratic (2845063707429297)⟩, ⟨25145,.quadratic (2844987781469938)⟩, ⟨25146,.quadratic (2844961877103108)⟩, ⟨25147,.quadratic (2844887621839249)⟩, ⟨25148,.quadratic (2844814086915536)⟩, ⟨25149,.quadratic (2844738532020392)⟩, ⟨25150,.quadratic (2844713550832403)⟩, ⟨25151,.quadratic (2844638209493630)⟩, ⟨25152,.quadratic (2844566095334808)⟩, ⟨25153,.quadratic (2844490912514309)⟩, ⟨25154,.quadratic (2844465801863459)⟩, ⟨25155,.quadratic (2844392115584591)⟩, ⟨25156,.quadratic (2844362021861610)⟩, ⟨25157,.quadratic (2844286757428605)⟩, ⟨25158,.quadratic (2844261714488409)⟩, ⟨25159,.quadratic (2844188127937120)⟩, ⟨25160,.quadratic (2844116311759085)⟩, ⟨25161,.quadratic (2844041420697530)⟩, ⟨25162,.quadratic (2844016837808989)⟩, ⟨25163,.quadratic (2843943627189020)⟩, ⟨25164,.quadratic (2843872188158502)⟩, ⟨25165,.quadratic (2843797671531218)⟩, ⟨25166,.quadratic (2843773431685050)⟩, ⟨25167,.quadratic (2843700415447743)⟩, ⟨25168,.quadratic (2843671149461747)⟩, ⟨25169,.quadratic (2843596552583925)⟩, ⟨25170,.quadratic (2843571909745553)⟩, ⟨25171,.quadratic (2843500471090746)⟩, ⟨25172,.quadratic (2843429333033637)⟩, ⟨25173,.quadratic (2843355112257085)⟩, ⟨25174,.quadratic (2843331401570574)⟩, ⟨25175,.quadratic (2843258876056842)⟩, ⟨25176,.quadratic (2843189173874929)⟩, ⟨25177,.quadratic (2843115330415169)⟩, ⟨25178,.quadratic (2843091488510521)⟩, ⟨25179,.quadratic (2843020641673358)⟩, ⟨25180,.quadratic (2842991157479283)⟩, ⟨25181,.quadratic (2842917234727535)⟩, ⟨25182,.quadratic (2842893459197198)⟩, ⟨25183,.quadratic (2842822714175592)⟩, ⟨25184,.quadratic (2842753320026443)⟩, ⟨25185,.quadratic (2842679776453324)⟩, ⟨25186,.quadratic (2842656468779509)⟩, ⟨25187,.quadratic (2842586108376445)⟩, ⟨25188,.quadratic (2842517097083837)⟩, ⟨25189,.quadratic (2842443933447452)⟩, ⟨25190,.quadratic (2842420976662511)⟩, ⟨25191,.quadratic (2842350812213093)⟩, ⟨25192,.quadratic (2842322174062840)⟩, ⟨25193,.quadratic (2842248932504664)⟩, ⟨25194,.quadratic (2842225565317231)⟩, ⟨25195,.quadratic (2842156999597917)⟩, ⟨25196,.quadratic (2842088299285720)⟩, ⟨25197,.quadratic (2842015438943231)⟩, ⟨25198,.quadratic (2841993011795652)⟩, ⟨25199,.quadratic (2841923335624315)⟩, ⟨25200,.quadratic (2841856085839441)⟩, ⟨25201,.quadratic (2841783607410317)⟩, ⟨25202,.quadratic (2841761052954852)⟩, ⟨25203,.quadratic (2841693072296423)⟩, ⟨25204,.quadratic (2841664223315537)⟩, ⟨25205,.quadratic (2841591667749027)⟩, ⟨25206,.quadratic (2841569181969640)⟩, ⟨25207,.quadratic (2841501310407656)⟩, ⟨25208,.quadratic (2841434378452934)⟩, ⟨25209,.quadratic (2841362206558795)⟩, ⟨30457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21730,.truncation 3⟩, ⟨27776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18247,.truncation 4⟩, ⟨23911,.truncation 2⟩, ⟨25095,.neighbor⟩, ⟨25209,.truncation 2⟩, ⟨31257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20625,.truncation 3⟩, ⟨21730,.neighbor⟩, ⟨27388,.truncation 1⟩, ⟨27776,.neighbor⟩, ⟨28576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18247,.truncation 4⟩, ⟨23911,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20624,.truncation 3⟩, ⟨21730,.neighbor⟩, ⟨27388,.truncation 1⟩, ⟨28576,.neighbor⟩, ⟨28688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18247,.truncation 4⟩, ⟨23911,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20560,.truncation 3⟩, ⟨21730,.neighbor⟩, ⟨27388,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1382

private def plans : List Plan := [⟨Stage1381.overrides,Stage1381.pieces⟩, ⟨Stage1382.overrides,Stage1382.pieces⟩]

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 1382 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3477 (ordinaryHeadBands% 3477,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1380 Rebate800OrdinaryScanReads1378To1380.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1380<headSlot k) (high : headSlot k≤1382) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1381 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1382 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1381=3477 by decide +kernel] at lower
  rw [show firstHeadScore 1382=3481 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3477≤k := lower.trans starts
  have beforeEnd : k<3489 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1380 1382
    Rebate800OrdinaryScanReads1378To1380.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1380To1382

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1382To1384

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

namespace Stage1383

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18231,.truncation 4⟩, ⟨25083,.truncation 2⟩, ⟨25084,.quadratic (2848642946045026)⟩, ⟨25085,.quadratic (2848564327137258)⟩, ⟨25086,.quadratic (2848528508777950)⟩, ⟨25087,.quadratic (2848450081194209)⟩, ⟨25088,.quadratic (2848376053060029)⟩, ⟨25089,.quadratic (2848297794807612)⟩, ⟨25090,.quadratic (2848262871613683)⟩, ⟨25091,.quadratic (2848184806916297)⟩, ⟨25092,.quadratic (2848112170685700)⟩, ⟨25093,.quadratic (2848034274696088)⟩, ⟨25094,.quadratic (2848000633381208)⟩, ⟨25095,.quadratic (2847922756027754)⟩, ⟨25096,.quadratic (2847896580765263)⟩, ⟨25097,.quadratic (2847818600867747)⟩, ⟨25098,.quadratic (2847785031309143)⟩, ⟨25099,.quadratic (2847707248289609)⟩, ⟨25100,.quadratic (2847633469352710)⟩, ⟨25101,.quadratic (2847555852535281)⟩, ⟨25102,.quadratic (2847524160932030)⟩, ⟨25103,.quadratic (2847446743406882)⟩, ⟨25104,.quadratic (2847373333736627)⟩, ⟨25105,.quadratic (2847296081440110)⟩, ⟨25106,.quadratic (2847264704595941)⟩, ⟨25107,.quadratic (2847187475705910)⟩, ⟨25108,.quadratic (2847160678213262)⟩, ⟨25109,.quadratic (2847083343652656)⟩, ⟨25110,.quadratic (2847053019218112)⟩, ⟨25111,.quadratic (2846975886357808)⟩, ⟨25112,.quadratic (2846901327754546)⟩, ⟨25113,.quadratic (2846824358461151)⟩, ⟨25114,.quadratic (2846794944426318)⟩, ⟨25115,.quadratic (2846718178744571)⟩, ⟨25116,.quadratic (2846645023099933)⟩, ⟨25117,.quadratic (2846568420492151)⟩, ⟨25118,.quadratic (2846540305923349)⟩, ⟨25119,.quadratic (2846463729678686)⟩, ⟨25120,.quadratic (2846435269273498)⟩, ⟨25121,.quadratic (2846358583804231)⟩, ⟨25122,.quadratic (2846330543168804)⟩, ⟨25123,.quadratic (2846254063074026)⟩, ⟨25124,.quadratic (2846179752689329)⟩, ⟨25125,.quadratic (2846103434473167)⟩, ⟨25126,.quadratic (2846077287989874)⟩, ⟨25127,.quadratic (2846001177217472)⟩, ⟨25128,.quadratic (2845927236733507)⟩, ⟨25129,.quadratic (2845851286739531)⟩, ⟨25130,.quadratic (2845825473967401)⟩, ⟨25131,.quadratic (2845749552939487)⟩, ⟨25132,.quadratic (2845720458285544)⟩, ⟨25133,.quadratic (2845644425316233)⟩, ⟨25134,.quadratic (2845619668340911)⟩, ⟨25135,.quadratic (2845543845048972)⟩, ⟨25136,.quadratic (2845470195261570)⟩, ⟨25137,.quadratic (2845394531846513)⟩, ⟨25138,.quadratic (2845369241613536)⟩, ⟨25139,.quadratic (2845293788931080)⟩, ⟨25140,.quadratic (2845221554521483)⟩, ⟨25141,.quadratic (2845146261463827)⟩, ⟨25142,.quadratic (2845122295979082)⟩, ⟨25143,.quadratic (2845047035132148)⟩, ⟨25144,.quadratic (2845017716935909)⟩, ⟨25145,.quadratic (2844942342068372)⟩, ⟨25146,.quadratic (2844916988498359)⟩, ⟨25147,.quadratic (2844843284606100)⟩, ⟨25148,.quadratic (2844771346880887)⟩, ⟨25149,.quadratic (2844696343801016)⟩, ⟨25150,.quadratic (2844672902368634)⟩, ⟨25151,.quadratic (2844598114201841)⟩, ⟨25152,.quadratic (2844526551865833)⟩, ⟨25153,.quadratic (2844451921801420)⟩, ⟨25154,.quadratic (2844427363784562)⟩, ⟨25155,.quadratic (2844354231302693)⟩, ⟨25156,.quadratic (2844325739770141)⟩, ⟨25157,.quadratic (2844251029398443)⟩, ⟨25158,.quadratic (2844227530732893)⟩, ⟨25159,.quadratic (2844154499302659)⟩, ⟨25160,.quadratic (2844083237043802)⟩, ⟨25161,.quadratic (2844008901317031)⟩, ⟨25162,.quadratic (2843984873160012)⟩, ⟨25163,.quadratic (2843912218255834)⟩, ⟨25164,.quadratic (2843842386368287)⟩, ⟨25165,.quadratic (2843768426073692)⟩, ⟨25166,.quadratic (2843745740916170)⟩, ⟨25167,.quadratic (2843673282161583)⟩, ⟨25168,.quadratic (2843644572411409)⟩, ⟨25169,.quadratic (2843570533293052)⟩, ⟨25170,.quadratic (2843546447726987)⟩, ⟨25171,.quadratic (2843475567766761)⟩, ⟨25172,.quadratic (2843406042272549)⟩, ⟨25173,.quadratic (2843332381064415)⟩, ⟨25174,.quadratic (2843310226648952)⟩, ⟨25175,.quadratic (2843238261280394)⟩, ⟨25176,.quadratic (2843169117661609)⟩, ⟨25177,.quadratic (2843095835245267)⟩, ⟨25178,.quadratic (2843072553435554)⟩, ⟨25179,.quadratic (2843002267464265)⟩, ⟨25180,.quadratic (2842974400650657)⟩, ⟨25181,.quadratic (2842901039744022)⟩, ⟨25182,.quadratic (2842878828955734)⟩, ⟨25183,.quadratic (2842808645869729)⟩, ⟨25184,.quadratic (2842739811895645)⟩, ⟨25185,.quadratic (2842666830803335)⟩, ⟨25186,.quadratic (2842644084168462)⟩, ⟨25187,.quadratic (2842574285770374)⟩, ⟨25188,.quadratic (2842506896310636)⟩, ⟨25189,.quadratic (2842434295865575)⟩, ⟨25190,.quadratic (2842412902131672)⟩, ⟨25191,.quadratic (2842343300896458)⟩, ⟨25192,.quadratic (2842315224200554)⟩, ⟨25193,.quadratic (2842242546757511)⟩, ⟨25194,.quadratic (2842219741610123)⟩, ⟨25195,.quadratic (2842151739330506)⟩, ⟨25196,.quadratic (2842084666013661)⟩, ⟨25197,.quadratic (2842012370983732)⟩, ⟨25198,.quadratic (2841991510248603)⟩, ⟨25199,.quadratic (2841922399094208)⟩, ⟨25200,.quadratic (2841855713064675)⟩, ⟨30453,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21717,.truncation 3⟩, ⟨27768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18230,.truncation 4⟩, ⟨23899,.truncation 2⟩, ⟨25083,.neighbor⟩, ⟨25201,.truncation 2⟩, ⟨31253,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20609,.truncation 3⟩, ⟨21717,.neighbor⟩, ⟨27380,.truncation 1⟩, ⟨27768,.neighbor⟩, ⟨28568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18229,.truncation 4⟩, ⟨23899,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32053,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20608,.truncation 3⟩, ⟨21717,.neighbor⟩, ⟨27380,.truncation 1⟩, ⟨28568,.neighbor⟩, ⟨28682,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18229,.truncation 4⟩, ⟨23899,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32853,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20545,.truncation 3⟩, ⟨21717,.neighbor⟩, ⟨27380,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1383

namespace Stage1384

def overrides : ℕ → Bool → List (ℕ × ℤ)
  | 4, true => [(29489,4578864592007945), (29493,4580004759503122), (29496,4580859558487244), (29497,4581145126101336)]
  | 5, true => [(29489,5113778679859340), (29493,5115364754769413), (29496,5116554288320572), (29497,5116951573598568)]
  | 6, true => [(29489,5648692767710736), (29493,5650724750035704), (29496,5652249018153900), (29497,5652758021095800)]
  | 7, true => [(29489,6183606855562131), (29493,6186084745301995), (29496,6187943747987227), (29497,6188564468593032)]
  | _, _ => []

def pieces : ℕ → Bool → List Piece
  | 0, true => [⟨18213,.truncation 4⟩, ⟨25071,.truncation 2⟩, ⟨25072,.quadratic (2849304135372458)⟩, ⟨25073,.quadratic (2849225419536084)⟩, ⟨25074,.quadratic (2849187909042437)⟩, ⟨25075,.quadratic (2849109380391450)⟩, ⟨25076,.quadratic (2849036661648590)⟩, ⟨25077,.quadratic (2848958305459896)⟩, ⟨25078,.quadratic (2848921686510881)⟩, ⟨25079,.quadratic (2848843519511631)⟩, ⟨25080,.quadratic (2848772189552411)⟩, ⟨25081,.quadratic (2848694194403150)⟩, ⟨25082,.quadratic (2848658842628253)⟩, ⟨25083,.quadratic (2848580862691664)⟩, ⟨25084,.quadratic (2848556868960370)⟩, ⟨25085,.quadratic (2848478790270682)⟩, ⟨25086,.quadratic (2848443512736136)⟩, ⟨25087,.quadratic (2848365626916064)⟩, ⟨25088,.quadratic (2848293163177334)⟩, ⟨25089,.quadratic (2848215446260037)⟩, ⟨25090,.quadratic (2848182034895046)⟩, ⟨25091,.quadratic (2848104513231364)⟩, ⟨25092,.quadratic (2848032418867324)⟩, ⟨25093,.quadratic (2847955065124000)⟩, ⟨25094,.quadratic (2847921966043567)⟩, ⟨25095,.quadratic (2847844632160927)⟩, ⟨25096,.quadratic (2847820026289440)⟩, ⟨25097,.quadratic (2847742589596930)⟩, ⟨25098,.quadratic (2847710536690077)⟩, ⟨25099,.quadratic (2847633298420485)⟩, ⟨25100,.quadratic (2847560063034623)⟩, ⟨25101,.quadratic (2847482990476535)⟩, ⟨25102,.quadratic (2847451843168168)⟩, ⟨25103,.quadratic (2847374970483099)⟩, ⟨25104,.quadratic (2847303134997170)⟩, ⟨25105,.quadratic (2847226427780056)⟩, ⟨25106,.quadratic (2847196570839520)⟩, ⟨25107,.quadratic (2847119887763271)⟩, ⟨25108,.quadratic (2847093634913220)⟩, ⟨25109,.quadratic (2847016845869788)⟩, ⟨25110,.quadratic (2846987066709289)⟩, ⟨25111,.quadratic (2846910479697245)⟩, ⟨25112,.quadratic (2846837499154063)⟩, ⟨25113,.quadratic (2846761075960216)⟩, ⟨25114,.quadratic (2846733182644164)⟩, ⟨25115,.quadratic (2846656963696940)⟩, ⟨25116,.quadratic (2846584353618327)⟩, ⟨25117,.quadratic (2846508297658101)⟩, ⟨25118,.quadratic (2846480729415843)⟩, ⟨25119,.quadratic (2846404700095321)⟩, ⟨25120,.quadratic (2846377821829700)⟩, ⟨25121,.quadratic (2846301683469891)⟩, ⟨25122,.quadratic (2846275167334187)⟩, ⟨25123,.quadratic (2846199235039840)⟩, ⟨25124,.quadratic (2846125471134566)⟩, ⟨25125,.quadratic (2846049700477429)⟩, ⟨25126,.quadratic (2846024101525318)⟩, ⟨25127,.quadratic (2845948538755458)⟩, ⟨25128,.quadratic (2845876184636421)⟩, ⟨25129,.quadratic (2845800783092158)⟩, ⟨25130,.quadratic (2845776502909633)⟩, ⟨25131,.quadratic (2845701131192792)⟩, ⟨25132,.quadratic (2845672584564784)⟩, ⟨25133,.quadratic (2845597100859770)⟩, ⟨25134,.quadratic (2845572893115163)⟩, ⟨25135,.quadratic (2845497619579099)⟩, ⟨25136,.quadratic (2845425561234946)⟩, ⟨25137,.quadratic (2845350448097432)⟩, ⟨25138,.quadratic (2845326691232337)⟩, ⟨25139,.quadratic (2845251789521869)⟩, ⟨25140,.quadratic (2845180105235203)⟩, ⟨25141,.quadratic (2845105363271875)⟩, ⟨25142,.quadratic (2845081948659575)⟩, ⟨25143,.quadratic (2845007239590697)⟩, ⟨25144,.quadratic (2844979517808965)⟩, ⟨25145,.quadratic (2844904694958037)⟩, ⟨25146,.quadratic (2844880880235000)⟩, ⟨25147,.quadratic (2844807729797912)⟩, ⟨25148,.quadratic (2844736344385768)⟩, ⟨25149,.quadratic (2844661894648651)⟩, ⟨25150,.quadratic (2844639006420647)⟩, ⟨25151,.quadratic (2844564772211333)⟩, ⟨25152,.quadratic (2844494811034321)⟩, ⟨25153,.quadratic (2844420735484154)⟩, ⟨25154,.quadratic (2844397720881776)⟩, ⟨25155,.quadratic (2844325143697286)⟩, ⟨25156,.quadratic (2844297206324380)⟩, ⟨25157,.quadratic (2844223051664754)⟩, ⟨25158,.quadratic (2844200108038280)⟩, ⟨25159,.quadratic (2844127632934170)⟩, ⟨25160,.quadratic (2844057977264756)⟩, ⟨25161,.quadratic (2843984198539327)⟩, ⟨25162,.quadratic (2843961724639283)⟩, ⟨25163,.quadratic (2843889628127223)⟩, ⟨25164,.quadratic (2843820353078760)⟩, ⟨25165,.quadratic (2843746951497198)⟩, ⟨25166,.quadratic (2843724824655783)⟩, ⟨25167,.quadratic (2843652924991463)⟩, ⟨25168,.quadratic (2843625826814901)⟩, ⟨25169,.quadratic (2843552347975109)⟩, ⟨25170,.quadratic (2843529818051810)⟩, ⟨25171,.quadratic (2843459498475976)⟩, ⟨25172,.quadratic (2843390531623939)⟩, ⟨25173,.quadratic (2843317431634939)⟩, ⟨25174,.quadratic (2843295837078125)⟩, ⟨25175,.quadratic (2843224432464134)⟩, ⟨25176,.quadratic (2843156904920918)⟩, ⟨25177,.quadratic (2843084184174921)⟩, ⟨25178,.quadratic (2843062465649199)⟩, ⟨25179,.quadratic (2842992741561857)⟩, ⟨25180,.quadratic (2842965434842084)⟩, ⟨25181,.quadratic (2842892636365308)⟩, ⟨25182,.quadratic (2842870986458429)⟩, ⟨25183,.quadratic (2842801365516212)⟩, ⟨25184,.quadratic (2842734152212735)⟩, ⟨25185,.quadratic (2842661734482424)⟩, ⟨25186,.quadratic (2842640549733350)⟩, ⟨25187,.quadratic (2842571314572482)⟩, ⟨25188,.quadratic (2842504486999264)⟩, ⟨25189,.quadratic (2842432451131890)⟩, ⟨25190,.quadratic (2842411619591193)⟩, ⟨25191,.quadratic (2842342582300428)⟩, ⟨30449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨21703,.truncation 3⟩, ⟨27760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨18213,.truncation 4⟩, ⟨23887,.truncation 2⟩, ⟨25071,.neighbor⟩, ⟨25191,.truncation 2⟩, ⟨31249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨20593,.truncation 3⟩, ⟨21703,.neighbor⟩, ⟨27372,.truncation 1⟩, ⟨27760,.neighbor⟩, ⟨28560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨18213,.truncation 4⟩, ⟨23887,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 2, false => [⟨20593,.truncation 3⟩, ⟨21703,.neighbor⟩, ⟨27372,.truncation 1⟩, ⟨28560,.neighbor⟩, ⟨28677,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 3, true => [⟨18212,.truncation 4⟩, ⟨23887,.truncation 2⟩, ⟨29492,.neighbor⟩, ⟨32849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 3, false => [⟨20529,.truncation 3⟩, ⟨21703,.neighbor⟩, ⟨27372,.truncation 1⟩, ⟨34048,.neighbor⟩]
  | _, _ => []

end Stage1384

private def plans : List Plan := [⟨Stage1383.overrides,Stage1383.pieces⟩, ⟨Stage1384.overrides,Stage1384.pieces⟩]

def packed := Rebate800OrdinaryBoundary1384.packed

abbrev endpoint := packed

private def localHead := Rebate800StageReads.headAt 3485 (ordinaryHeadBands% 3485,12)

def reads (slot : ℕ) (p : PackedState) : Bool := Rebate800StageReads.check 25000 localHead
  Rebate800StageReads.tailAt slot p.read

theorem checked : scanReads reads 1382 Rebate800OrdinaryScanReads1380To1382.packed plans=some endpoint :=
  checkRebate800Lower% "ordinary scan" (some endpoint)



open Rebate800Schedule (headSlot level_mono)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

private theorem coveredHead (k : ℕ) (firstScore : 1600≤k) (lastScore : k<8193)
    (low : 1382<headSlot k) (high : headSlot k≤1384) :
    Rebate800RightEndpoints.checkCoverAt 25000 k 0 (localHead k).bands = true := by
  have lower : firstHeadScore 1383 ≤ firstHeadScore (headSlot k) := max_le_max le_rfl (level_mono low)
  have upper : firstHeadScore (headSlot k) ≤ firstHeadScore 1384 := max_le_max le_rfl (level_mono high)
  rw [show firstHeadScore 1383=3485 by decide +kernel] at lower
  rw [show firstHeadScore 1384=3489 by decide +kernel] at upper
  obtain ⟨starts,ends⟩ := head_window firstScore lastScore
  have atStart : 3485≤k := lower.trans starts
  have beforeEnd : k<3497 := by omega
  interval_cases k <;> decide +kernel
theorem block : Rebate800StageReads.CertifiedBlock 25000 1382 1384
    Rebate800OrdinaryScanReads1380To1382.packed packed :=
  Rebate800StageReads.certified_block_independent checked coveredHead Rebate800StageReads.routing_checked

#print axioms checked
#print axioms block

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanReads1382To1384

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1352To1384

theorem certified : Rebate800StageReads.CertifiedBlock 25000 1352 1384 Rebate800OrdinaryBoundary1352.packed Rebate800OrdinaryBoundary1384.packed :=
  (((((((((((((((Rebate800OrdinaryScanReads1352To1354.block).append Rebate800OrdinaryScanReads1354To1356.block).append Rebate800OrdinaryScanReads1356To1358.block).append Rebate800OrdinaryScanReads1358To1360.block).append Rebate800OrdinaryScanReads1360To1362.block).append Rebate800OrdinaryScanReads1362To1364.block).append Rebate800OrdinaryScanReads1364To1366.block).append Rebate800OrdinaryScanReads1366To1368.block).append Rebate800OrdinaryScanReads1368To1370.block).append Rebate800OrdinaryScanReads1370To1372.block).append Rebate800OrdinaryScanReads1372To1374.block).append Rebate800OrdinaryScanReads1374To1376.block).append Rebate800OrdinaryScanReads1376To1378.block).append Rebate800OrdinaryScanReads1378To1380.block).append Rebate800OrdinaryScanReads1380To1382.block).append Rebate800OrdinaryScanReads1382To1384.block

#print axioms certified

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryScanBatch1352To1384

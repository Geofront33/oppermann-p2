import OppermannP2.HalfTerminalQuadraticStockArchivedSeam
import OppermannP2.HalfTerminalQuadraticLateProjectedReplay
import OppermannP2.HalfTerminalQuadraticStock64ChordObservation

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation

open OrdinaryPackedRuns (PackedState)
open ExtendedCover.Stock64 (observeHead)

noncomputable def lateProjectedObservation (j : ℕ) (words : PackedState) : Bool :=
  if j < 2400 then observeHead j words.headWords else true

end OppermannP2.HalfTerminalQuadratic.StockContinuation

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2336To2340

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def runs2337 : ℕ → Bool → List Piece
  | 0, true => [⟨10935,.truncation 2⟩, ⟨10936,.quadratic (3268537718475191)⟩, ⟨10937,.quadratic (3268467843011309)⟩, ⟨10938,.quadratic (3268407657830598)⟩, ⟨10939,.quadratic (3268337309606040)⟩, ⟨10940,.quadratic (3268267664297972)⟩, ⟨10941,.quadratic (3268197792622984)⟩, ⟨10942,.quadratic (3268137622767897)⟩, ⟨10943,.quadratic (3268067308086194)⟩, ⟨10944,.quadratic (3268003784148641)⟩, ⟨10945,.quadratic (3267933957478817)⟩, ⟨10946,.quadratic (3267873822601752)⟩, ⟨10947,.quadratic (3267803541994453)⟩, ⟨10948,.quadratic (3267733967390937)⟩, ⟨10949,.quadratic (3267664166414915)⟩, ⟨10950,.quadratic (3267604065732358)⟩, ⟨10951,.quadratic (3267533818726143)⟩, ⟨25737,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17945,.truncation 1⟩, ⟨18336,.neighbor⟩, ⟨19136,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2338 : ℕ → Bool → List Piece
  | 0, true => [⟨10911,.truncation 2⟩, ⟨10912,.quadratic (3268910456969124)⟩, ⟨10913,.quadratic (3268840619890543)⟩, ⟨10914,.quadratic (3268780494894421)⟩, ⟨10915,.quadratic (3268710189317009)⟩, ⟨10916,.quadratic (3268640581903271)⟩, ⟨10917,.quadratic (3268570748562868)⟩, ⟨10918,.quadratic (3268510639393143)⟩, ⟨10919,.quadratic (3268440367269028)⟩, ⟨10920,.quadratic (3268376863209073)⟩, ⟨10921,.quadratic (3268307074798564)⟩, ⟨10922,.quadratic (3268247000555295)⟩, ⟨10923,.quadratic (3268176762413142)⟩, ⟨10924,.quadratic (3268107225510006)⟩, ⟨10925,.quadratic (3268037462674929)⟩, ⟨10926,.quadratic (3267977422579963)⟩, ⟨10927,.quadratic (3267907217949471)⟩, ⟨25729,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17929,.truncation 1⟩, ⟨18320,.neighbor⟩, ⟨19120,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2339 : ℕ → Bool → List Piece
  | 0, true => [⟨10887,.truncation 2⟩, ⟨10888,.quadratic (3269282592526852)⟩, ⟨10889,.quadratic (3269212793829768)⟩, ⟨10890,.quadratic (3269152728854089)⟩, ⟨10891,.quadratic (3269082465903530)⟩, ⟨10892,.quadratic (3269012896385711)⟩, ⟨10893,.quadratic (3268943101379839)⟩, ⟨10894,.quadratic (3268883052729216)⟩, ⟨10895,.quadratic (3268812823144124)⟩, ⟨10896,.quadratic (3268749339044480)⟩, ⟨10897,.quadratic (3268679588890650)⟩, ⟨10898,.quadratic (3268619575118027)⟩, ⟨10899,.quadratic (3268549379421672)⟩, ⟨10900,.quadratic (3268479880219687)⟩, ⟨10901,.quadratic (3268410155525268)⟩, ⟨10902,.quadratic (3268350175850144)⟩, ⟨10903,.quadratic (3268280013576246)⟩, ⟨25721,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17913,.truncation 1⟩, ⟨18304,.neighbor⟩, ⟨19104,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2340 : ℕ → Bool → List Piece
  | 0, true => [⟨10863,.truncation 2⟩, ⟨10864,.quadratic (3269654126677541)⟩, ⟨10865,.quadratic (3269584366355410)⟩, ⟨10866,.quadratic (3269524361239677)⟩, ⟨10867,.quadratic (3269454140897027)⟩, ⟨10868,.quadratic (3269384609278830)⟩, ⟨10869,.quadratic (3269314852609626)⟩, ⟨10870,.quadratic (3269254864314815)⟩, ⟨10871,.quadratic (3269184677249037)⟩, ⟨10872,.quadratic (3269121213187301)⟩, ⟨10873,.quadratic (3269051501285259)⟩, ⟨10874,.quadratic (3268991547814214)⟩, ⟨10875,.quadratic (3268921394544240)⟩, ⟨10876,.quadratic (3268851933048436)⟩, ⟨10877,.quadratic (3268782246496458)⟩, ⟨10878,.quadratic (3268722327079931)⟩, ⟨10879,.quadratic (3268652207145245)⟩, ⟨25713,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17897,.truncation 1⟩, ⟨18288,.neighbor⟩, ⟨19088,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def recipes : List (ℕ → Bool → List Piece) := [runs2337, runs2338, runs2339, runs2340]

def endpoint : PackedState := lateProjectedEndpoint% "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/stock-late-batches/2336-to-2340/endpoint.bin"

theorem receipt : plan.scanProjectedLateReads lateProjectedObservation 2336
    archivedSeamWords recipes=some endpoint := lateStockEq% "LateProjected2336To2340"

theorem verified {n A lo hi : ℕ} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1)) :
    plan.ProjectedState n A lo 2340 endpoint ∧
      ∀ j, 2336<j → j≤2340 → ∃ words : PackedState,
        plan.ProjectedState n A lo j words ∧ lateProjectedObservation j words=true :=
  plan.scanProjectedLateReads_sound receipt (by decide +kernel)
    (by decide) (by decide) large fits band scope side (plan.projectedState_of_full (archived_seam_state large fits band scope side))

end
end OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2336To2340

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2340To2348

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def runs2341 : ℕ → Bool → List Piece
  | 0, true => [⟨10839,.truncation 2⟩, ⟨10840,.quadratic (3270025060947479)⟩, ⟨10841,.quadratic (3269955338997312)⟩, ⟨10842,.quadratic (3269895393584427)⟩, ⟨10843,.quadratic (3269825215830688)⟩, ⟨10844,.quadratic (3269755722112417)⟩, ⟨10845,.quadratic (3269686003777843)⟩, ⟨10846,.quadratic (3269626075671729)⟩, ⟨10847,.quadratic (3269555931104684)⟩, ⟨10848,.quadratic (3269492487160845)⟩, ⟨10849,.quadratic (3269422813506143)⟩, ⟨10850,.quadratic (3269362920176312)⟩, ⟨10851,.quadratic (3269292809315462)⟩, ⟨10852,.quadratic (3269223385527777)⟩, ⟨10853,.quadratic (3269153737119500)⟩, ⟨10854,.quadratic (3269093877794835)⟩, ⟨10855,.quadratic (3269023800178798)⟩, ⟨25705,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17881,.truncation 1⟩, ⟨18272,.neighbor⟩, ⟨19072,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2342 : ℕ → Bool → List Piece
  | 0, true => [⟨10815,.truncation 2⟩, ⟨10816,.quadratic (3270395396863802)⟩, ⟨10817,.quadratic (3270325713279846)⟩, ⟨10818,.quadratic (3270265827405410)⟩, ⟨10819,.quadratic (3270195692218899)⟩, ⟨10820,.quadratic (3270126236400805)⟩, ⟨10821,.quadratic (3270056556400857)⟩, ⟨10822,.quadratic (3269996688323138)⟩, ⟨10823,.quadratic (3269926586236733)⟩, ⟨10824,.quadratic (3269863162491072)⟩, ⟨10825,.quadratic (3269793527079534)⟩, ⟨10826,.quadratic (3269733693726537)⟩, ⟨10827,.quadratic (3269663625254104)⟩, ⟨10828,.quadratic (3269594239174993)⟩, ⟨10829,.quadratic (3269524628909383)⟩, ⟨10830,.quadratic (3269464829513649)⟩, ⟨10831,.quadratic (3269394794197531)⟩, ⟨25697,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17865,.truncation 1⟩, ⟨18256,.neighbor⟩, ⟨19056,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2343 : ℕ → Bool → List Piece
  | 0, true => [⟨10791,.truncation 2⟩, ⟨10792,.quadratic (3270765135935667)⟩, ⟨10793,.quadratic (3270695490712012)⟩, ⟨10794,.quadratic (3270635664219661)⟩, ⟨10795,.quadratic (3270565571582540)⟩, ⟨10796,.quadratic (3270496153667247)⟩, ⟨10797,.quadratic (3270426512001083)⟩, ⟨10798,.quadratic (3270366703789310)⟩, ⟨10799,.quadratic (3270296644162430)⟩, ⟨10800,.quadratic (3270233240690728)⟩, ⟨10801,.quadratic (3270163643516811)⟩, ⟨10802,.quadratic (3270103869976652)⟩, ⟨10803,.quadratic (3270033843873641)⟩, ⟨10804,.quadratic (3269964495505926)⟩, ⟨10805,.quadratic (3269894923383607)⟩, ⟨10806,.quadratic (3269835183756532)⟩, ⟨10807,.quadratic (3269765190722238)⟩, ⟨25689,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17849,.truncation 1⟩, ⟨18240,.neighbor⟩, ⟨19040,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2344 : ℕ → Bool → List Piece
  | 0, true => [⟨10767,.truncation 2⟩, ⟨10768,.quadratic (3271134279677981)⟩, ⟨10769,.quadratic (3271064672811071)⟩, ⟨10770,.quadratic (3271004905542870)⟩, ⟨10771,.quadratic (3270934855433933)⟩, ⟨10772,.quadratic (3270865475421330)⟩, ⟨10773,.quadratic (3270795872086251)⟩, ⟨10774,.quadratic (3270736123578187)⟩, ⟨10775,.quadratic (3270666106390607)⟩, ⟨10776,.quadratic (3270602723270051)⟩, ⟨10777,.quadratic (3270533164329898)⟩, ⟨10778,.quadratic (3270473450443289)⟩, ⟨10779,.quadratic (3270403466691184)⟩, ⟨10780,.quadratic (3270334156036344)⟩, ⟨10781,.quadratic (3270264622055523)⟩, ⟨10782,.quadratic (3270204942034727)⟩, ⟨10783,.quadratic (3270134991261389)⟩, ⟨25681,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17833,.truncation 1⟩, ⟨18224,.neighbor⟩, ⟨19024,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2345 : ℕ → Bool → List Piece
  | 0, true => [⟨10743,.truncation 2⟩, ⟨10744,.quadratic (3271502829598605)⟩, ⟨10745,.quadratic (3271433261081892)⟩, ⟨10746,.quadratic (3271373552879059)⟩, ⟨10747,.quadratic (3271303545277754)⟩, ⟨10748,.quadratic (3271234203168159)⟩, ⟨10749,.quadratic (3271164638163481)⟩, ⟨10750,.quadratic (3271104949198420)⟩, ⟨10751,.quadratic (3271034974431050)⟩, ⟨10752,.quadratic (3270971611738210)⟩, ⟨10753,.quadratic (3270902091026328)⟩, ⟨10754,.quadratic (3270842436631215)⟩, ⟨10755,.quadratic (3270772495209110)⟩, ⟨10756,.quadratic (3270703222267551)⟩, ⟨10757,.quadratic (3270633726427881)⟩, ⟨10758,.quadratic (3270574105852904)⟩, ⟨10759,.quadratic (3270504197321618)⟩, ⟨25673,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17817,.truncation 1⟩, ⟨18208,.neighbor⟩, ⟨19008,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2346 : ℕ → Bool → List Piece
  | 0, true => [⟨10719,.truncation 2⟩, ⟨10720,.quadratic (3271870787195095)⟩, ⟨10721,.quadratic (3271801257021916)⟩, ⟨10722,.quadratic (3271741607730258)⟩, ⟨10723,.quadratic (3271671642617048)⟩, ⟨10724,.quadratic (3271602338411259)⟩, ⟨10725,.quadratic (3271532811734983)⟩, ⟨10726,.quadratic (3271473182152797)⟩, ⟨10727,.quadratic (3271403249784479)⟩, ⟨10728,.quadratic (3271339907593451)⟩, ⟨10729,.quadratic (3271270425104261)⟩, ⟨10730,.quadratic (3271210830040941)⟩, ⟨10731,.quadratic (3271140930929842)⟩, ⟨10732,.quadratic (3271071695703184)⟩, ⟨10733,.quadratic (3271002238002951)⟩, ⟨10734,.quadratic (3270942676713477)⟩, ⟨10735,.quadratic (3270872810405190)⟩, ⟨25665,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17801,.truncation 1⟩, ⟨18192,.neighbor⟩, ⟨18992,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2347 : ℕ → Bool → List Piece
  | 0, true => [⟨10695,.truncation 2⟩, ⟨10696,.quadratic (3272238153966676)⟩, ⟨10697,.quadratic (3272168662131622)⟩, ⟨10698,.quadratic (3272109071594020)⟩, ⟨10699,.quadratic (3272039148947562)⟩, ⟨10700,.quadratic (3271969882644317)⟩, ⟨10701,.quadratic (3271900394294830)⟩, ⟨10702,.quadratic (3271840823937213)⟩, ⟨10703,.quadratic (3271770933947481)⟩, ⟨10704,.quadratic (3271707612333239)⟩, ⟨10705,.quadratic (3271638168060500)⟩, ⟨10706,.quadratic (3271578632169349)⟩, ⟨10707,.quadratic (3271508775349221)⟩, ⟨10708,.quadratic (3271439577837674)⟩, ⟨10709,.quadratic (3271370158276735)⟩, ⟨10710,.quadratic (3271310656114779)⟩, ⟨10711,.quadratic (3271240832008725)⟩, ⟨25657,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17785,.truncation 1⟩, ⟨18176,.neighbor⟩, ⟨18976,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2348 : ℕ → Bool → List Piece
  | 0, true => [⟨10671,.truncation 2⟩, ⟨10672,.quadratic (3272604931403411)⟩, ⟨10673,.quadratic (3272535477900926)⟩, ⟨10674,.quadratic (3272475945962989)⟩, ⟨10675,.quadratic (3272406065762383)⟩, ⟨10676,.quadratic (3272336837360434)⟩, ⟨10677,.quadratic (3272267387333912)⟩, ⟨10678,.quadratic (3272207876041345)⟩, ⟨10679,.quadratic (3272138028409898)⟩, ⟨10680,.quadratic (3272074727447404)⟩, ⟨10681,.quadratic (3272005321386133)⟩, ⟨10682,.quadratic (3271945844509845)⟩, ⟨10683,.quadratic (3271876029960533)⟩, ⟨10684,.quadratic (3271806870163313)⟩, ⟨10685,.quadratic (3271737488739092)⟩, ⟨10686,.quadratic (3271678045544875)⟩, ⟨10687,.quadratic (3271608263621085)⟩, ⟨25649,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17769,.truncation 1⟩, ⟨18160,.neighbor⟩, ⟨18960,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def recipes : List (ℕ → Bool → List Piece) := [runs2341, runs2342, runs2343, runs2344, runs2345, runs2346, runs2347, runs2348]

def endpoint : PackedState := lateProjectedEndpoint% "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/stock-late-batches/2340-to-2348/endpoint.bin"

theorem receipt : plan.scanProjectedLateReads lateProjectedObservation 2340
    LateProjected2336To2340.endpoint recipes=some endpoint := lateStockEq% "LateProjected2340To2348"

theorem verified {n A lo hi : ℕ} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1)) :
    plan.ProjectedState n A lo 2348 endpoint ∧
      ∀ j, 2340<j → j≤2348 → ∃ words : PackedState,
        plan.ProjectedState n A lo j words ∧ lateProjectedObservation j words=true :=
  plan.scanProjectedLateReads_sound receipt (by decide +kernel)
    (by decide) (by decide) large fits band scope side ((LateProjected2336To2340.verified large fits band scope side).1)

end
end OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2340To2348

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2348To2356

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def runs2349 : ℕ → Bool → List Piece
  | 0, true => [⟨10647,.truncation 2⟩, ⟨10648,.quadratic (3272971120991948)⟩, ⟨10649,.quadratic (3272901705814647)⟩, ⟨10650,.quadratic (3272842232320435)⟩, ⟨10651,.quadratic (3272772394544347)⟩, ⟨10652,.quadratic (3272703204043702)⟩, ⟨10653,.quadratic (3272633792337960)⟩, ⟨10654,.quadratic (3272574339955931)⟩, ⟨10655,.quadratic (3272504534662325)⟩, ⟨10656,.quadratic (3272441254423385)⟩, ⟨10657,.quadratic (3272371886567605)⟩, ⟨10658,.quadratic (3272312468547103)⟩, ⟨10659,.quadratic (3272242696247190)⟩, ⟨10660,.quadratic (3272173574163822)⟩, ⟨10661,.quadratic (3272104230873308)⟩, ⟨10662,.quadratic (3272044846491819)⟩, ⟨10663,.quadratic (3271975106731019)⟩, ⟨25641,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17753,.truncation 1⟩, ⟨18144,.neighbor⟩, ⟨18944,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2350 : ℕ → Bool → List Piece
  | 0, true => [⟨10623,.truncation 2⟩, ⟨10624,.quadratic (3273336724210552)⟩, ⟨10625,.quadratic (3273267347352545)⟩, ⟨10626,.quadratic (3273207932151443)⟩, ⟨10627,.quadratic (3273138136779551)⟩, ⟨10628,.quadratic (3273068984179607)⟩, ⟨10629,.quadratic (3272999610791200)⟩, ⟨10630,.quadratic (3272940217160505)⟩, ⟨10631,.quadratic (3272870454182460)⟩, ⟨10632,.quadratic (3272807194738063)⟩, ⟨10633,.quadratic (3272737865081430)⟩, ⟨10634,.quadratic (3272678505760521)⟩, ⟨10635,.quadratic (3272608775690618)⟩, ⟨10636,.quadratic (3272539691322702)⟩, ⟨10637,.quadratic (3272470386164707)⟩, ⟨10638,.quadratic (3272411060439631)⟩, ⟨10639,.quadratic (3272341362820957)⟩, ⟨25633,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17737,.truncation 1⟩, ⟨18128,.neighbor⟩, ⟨18928,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2351 : ℕ → Bool → List Piece
  | 0, true => [⟨10599,.truncation 2⟩, ⟨10600,.quadratic (3273701742539598)⟩, ⟨10601,.quadratic (3273632403994117)⟩, ⟨10602,.quadratic (3273573046933803)⟩, ⟨10603,.quadratic (3273503293942726)⟩, ⟨10604,.quadratic (3273434179240085)⟩, ⟨10605,.quadratic (3273364844165105)⟩, ⟨10606,.quadratic (3273305509129488)⟩, ⟨10607,.quadratic (3273235788447169)⟩, ⟨10608,.quadratic (3273172549870253)⟩, ⟨10609,.quadratic (3273103258406612)⟩, ⟨10610,.quadratic (3273043957631598)⟩, ⟨10611,.quadratic (3272974269770318)⟩, ⟨10612,.quadratic (3272905223115226)⟩, ⟨10613,.quadratic (3272835956085887)⟩, ⟨10614,.quadratic (3272776688858446)⟩, ⟨10615,.quadratic (3272707033360838)⟩, ⟨25625,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18112,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17721,.truncation 1⟩, ⟨18112,.neighbor⟩, ⟨18912,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2352 : ℕ → Bool → List Piece
  | 0, true => [⟨10575,.truncation 2⟩, ⟨10576,.quadratic (3274066177449096)⟩, ⟨10577,.quadratic (3273996877207122)⟩, ⟨10578,.quadratic (3273937578133715)⟩, ⟨10579,.quadratic (3273867867502424)⟩, ⟨10580,.quadratic (3273798790696394)⟩, ⟨10581,.quadratic (3273729493932989)⟩, ⟨10582,.quadratic (3273670217340418)⟩, ⟨10583,.quadratic (3273600538932739)⟩, ⟨10584,.quadratic (3273537321292942)⟩, ⟨10585,.quadratic (3273468068014726)⟩, ⟨10586,.quadratic (3273408825628118)⟩, ⟨10587,.quadratic (3273339179953389)⟩, ⟨10588,.quadratic (3273270171009768)⟩, ⟨10589,.quadratic (3273200942106770)⟩, ⟨10590,.quadratic (3273141733225052)⟩, ⟨10591,.quadratic (3273072119829703)⟩, ⟨25617,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18096,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17705,.truncation 1⟩, ⟨18096,.neighbor⟩, ⟨18896,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2353 : ℕ → Bool → List Piece
  | 0, true => [⟨10551,.truncation 2⟩, ⟨10552,.quadratic (3274430030402949)⟩, ⟨10553,.quadratic (3274360768458484)⟩, ⟨10554,.quadratic (3274301527224306)⟩, ⟨10555,.quadratic (3274231858931160)⟩, ⟨10556,.quadratic (3274162820019436)⟩, ⟨10557,.quadratic (3274093561563111)⟩, ⟨10558,.quadratic (3274034343255969)⟩, ⟨10559,.quadratic (3273964707099884)⟩, ⟨10560,.quadratic (3273901510466807)⟩, ⟨10561,.quadratic (3273832295367120)⟩, ⟨10562,.quadratic (3273773111216627)⟩, ⟨10563,.quadratic (3273703507707934)⟩, ⟨10564,.quadratic (3273634536475608)⟩, ⟨10565,.quadratic (3273565345697229)⟩, ⟨10566,.quadratic (3273506195006428)⟩, ⟨10567,.quadratic (3273436623690971)⟩, ⟨25609,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18080,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17689,.truncation 1⟩, ⟨18080,.neighbor⟩, ⟨18880,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2354 : ℕ → Bool → List Piece
  | 0, true => [⟨10527,.truncation 2⟩, ⟨10528,.quadratic (3274793302866621)⟩, ⟨10529,.quadratic (3274724079212584)⟩, ⟨10530,.quadratic (3274664895665394)⟩, ⟨10531,.quadratic (3274595269686898)⟩, ⟨10532,.quadratic (3274526268665016)⟩, ⟨10533,.quadratic (3274457048510859)⟩, ⟨10534,.quadratic (3274397888338248)⟩, ⟨10535,.quadratic (3274328294413416)⟩, ⟨10536,.quadratic (3274265118857962)⟩, ⟨10537,.quadratic (3274195941930083)⟩, ⟨10538,.quadratic (3274136815862573)⟩, ⟨10539,.quadratic (3274067254497935)⟩, ⟨10540,.quadratic (3273998320972815)⟩, ⟨10541,.quadratic (3273929168313736)⟩, ⟨10542,.quadratic (3273870075659437)⟩, ⟨10543,.quadratic (3273800546402829)⟩, ⟨25601,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18064,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17673,.truncation 1⟩, ⟨18064,.neighbor⟩, ⟨18864,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2355 : ℕ → Bool → List Piece
  | 0, true => [⟨10503,.truncation 2⟩, ⟨10504,.quadratic (3275155996292898)⟩, ⟨10505,.quadratic (3275086810920200)⟩, ⟨10506,.quadratic (3275027684911569)⟩, ⟨10507,.quadratic (3274958101226004)⟩, ⟨10508,.quadratic (3274889138092852)⟩, ⟨10509,.quadratic (3274819956237895)⟩, ⟨10510,.quadratic (3274760854046942)⟩, ⟨10511,.quadratic (3274691302330825)⟩, ⟨10512,.quadratic (3274628147920078)⟩, ⟨10513,.quadratic (3274559009156570)⟩, ⟨10514,.quadratic (3274499941018137)⟩, ⟨10515,.quadratic (3274430421775608)⟩, ⟨10516,.quadratic (3274361525956176)⟩, ⟨10517,.quadratic (3274292411413748)⟩, ⟨10518,.quadratic (3274233376645848)⟩, ⟨10519,.quadratic (3274163889427556)⟩, ⟨25593,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18048,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17657,.truncation 1⟩, ⟨18048,.neighbor⟩, ⟨18848,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2356 : ℕ → Bool → List Piece
  | 0, true => [⟨10479,.truncation 2⟩, ⟨10480,.quadratic (3275518112135647)⟩, ⟨10481,.quadratic (3275448965036562)⟩, ⟨10482,.quadratic (3275389896419644)⟩, ⟨10483,.quadratic (3275320355004729)⟩, ⟨10484,.quadratic (3275251429756435)⟩, ⟨10485,.quadratic (3275182286195371)⟩, ⟨10486,.quadratic (3275123241832541)⟩, ⟨10487,.quadratic (3275053732302774)⟩, ⟨10488,.quadratic (3274990599104142)⟩, ⟨10489,.quadratic (3274921498496935)⟩, ⟨10490,.quadratic (3274862488137628)⟩, ⟨10491,.quadratic (3274793010995332)⟩, ⟨10492,.quadratic (3274724152880453)⟩, ⟨10493,.quadratic (3274655076451197)⟩, ⟨10494,.quadratic (3274596099415723)⟩, ⟨10495,.quadratic (3274526654213697)⟩, ⟨25585,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18032,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17641,.truncation 1⟩, ⟨18032,.neighbor⟩, ⟨18832,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def recipes : List (ℕ → Bool → List Piece) := [runs2349, runs2350, runs2351, runs2352, runs2353, runs2354, runs2355, runs2356]

def endpoint : PackedState := lateProjectedEndpoint% "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/stock-late-batches/2348-to-2356/endpoint.bin"

theorem receipt : plan.scanProjectedLateReads lateProjectedObservation 2348
    LateProjected2340To2348.endpoint recipes=some endpoint := lateStockEq% "LateProjected2348To2356"

theorem verified {n A lo hi : ℕ} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1)) :
    plan.ProjectedState n A lo 2356 endpoint ∧
      ∀ j, 2348<j → j≤2356 → ∃ words : PackedState,
        plan.ProjectedState n A lo j words ∧ lateProjectedObservation j words=true :=
  plan.scanProjectedLateReads_sound receipt (by decide +kernel)
    (by decide) (by decide) large fits band scope side ((LateProjected2340To2348.verified large fits band scope side).1)

end
end OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2348To2356

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2356To2364

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def runs2357 : ℕ → Bool → List Piece
  | 0, true => [⟨10455,.truncation 2⟩, ⟨10456,.quadratic (3275879651841463)⟩, ⟨10457,.quadratic (3275810543007592)⟩, ⟨10458,.quadratic (3275751531633583)⟩, ⟨10459,.quadratic (3275682032466173)⟩, ⟨10460,.quadratic (3275613145097771)⟩, ⟨10461,.quadratic (3275544039826812)⟩, ⟨10462,.quadratic (3275485053142498)⟩, ⟨10463,.quadratic (3275415585776847)⟩, ⟨10464,.quadratic (3275352473858634)⟩, ⟨10465,.quadratic (3275283411399709)⟩, ⟨10466,.quadratic (3275224458668780)⟩, ⟨10467,.quadratic (3275155023605006)⟩, ⟨10468,.quadratic (3275086203190048)⟩, ⟨10469,.quadratic (3275017164869639)⟩, ⟨10470,.quadratic (3274958245415807)⟩, ⟨10471,.quadratic (3274888842208124)⟩, ⟨25577,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18016,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17625,.truncation 1⟩, ⟨18016,.neighbor⟩, ⟨18816,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2358 : ℕ → Bool → List Piece
  | 0, true => [⟨10431,.truncation 2⟩, ⟨10432,.quadratic (3276240616852832)⟩, ⟨10433,.quadratic (3276171546275438)⟩, ⟨10434,.quadratic (3276112591996959)⟩, ⟨10435,.quadratic (3276043135054341)⟩, ⟨10436,.quadratic (3275974285562025)⟩, ⟨10437,.quadratic (3275905218575900)⟩, ⟨10438,.quadratic (3275846289419556)⟩, ⟨10439,.quadratic (3275776864195230)⟩, ⟨10440,.quadratic (3275713773624429)⟩, ⟨10441,.quadratic (3275644749305944)⟩, ⟨10442,.quadratic (3275585854053011)⟩, ⟨10443,.quadratic (3275516461045205)⟩, ⟨10444,.quadratic (3275447678325902)⟩, ⟨10445,.quadratic (3275378678110421)⟩, ⟨10446,.quadratic (3275319816088858)⟩, ⟨10447,.quadratic (3275250454853537)⟩, ⟨25569,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨18000,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17609,.truncation 1⟩, ⟨18000,.neighbor⟩, ⟨18800,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2359 : ℕ → Bool → List Piece
  | 0, true => [⟨10407,.truncation 2⟩, ⟨10408,.quadratic (3276601008605128)⟩, ⟨10409,.quadratic (3276531976275877)⟩, ⟨10410,.quadratic (3276473078946770)⟩, ⟨10411,.quadratic (3276403664206439)⟩, ⟨10412,.quadratic (3276334852587080)⟩, ⟨10413,.quadratic (3276265823880300)⟩, ⟨10414,.quadratic (3276206952103513)⟩, ⟨10415,.quadratic (3276137568997940)⟩, ⟨10416,.quadratic (3276074499838677)⟩, ⟨10417,.quadratic (3276005513651983)⟩, ⟨10418,.quadratic (3275946675726513)⟩, ⟨10419,.quadratic (3275877324752310)⟩, ⟨10420,.quadratic (3275808579726316)⟩, ⟨10421,.quadratic (3275739617611078)⟩, ⟨10422,.quadratic (3275680812873402)⟩, ⟨10423,.quadratic (3275611493588804)⟩, ⟨25561,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17984,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17593,.truncation 1⟩, ⟨17984,.neighbor⟩, ⟨18784,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2360 : ℕ → Bool → List Piece
  | 0, true => [⟨10383,.truncation 2⟩, ⟨10384,.quadratic (3276960828531312)⟩, ⟨10385,.quadratic (3276891834442406)⟩, ⟨10386,.quadratic (3276832993918673)⟩, ⟨10387,.quadratic (3276763621357466)⟩, ⟨10388,.quadratic (3276694847604974)⟩, ⟨10389,.quadratic (3276625857171254)⟩, ⟨10390,.quadratic (3276567042624227)⟩, ⟨10391,.quadratic (3276497701613575)⟩, ⟨10392,.quadratic (3276434653931419)⟩, ⟨10393,.quadratic (3276365705869435)⟩, ⟨10394,.quadratic (3276306925124229)⟩, ⟨10395,.quadratic (3276237616162163)⟩, ⟨10396,.quadratic (3276168908825635)⟩, ⟨10397,.quadratic (3276099984805361)⟩, ⟨10398,.quadratic (3276041237202318)⟩, ⟨10399,.quadratic (3275971959845388)⟩, ⟨25553,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17968,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17577,.truncation 1⟩, ⟨17968,.neighbor⟩, ⟨18768,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2361 : ℕ → Bool → List Piece
  | 0, true => [⟨10359,.truncation 2⟩, ⟨10360,.quadratic (3277320078062289)⟩, ⟨10361,.quadratic (3277251122203058)⟩, ⟨10362,.quadratic (3277192338338098)⟩, ⟨10363,.quadratic (3277123007931874)⟩, ⟨10364,.quadratic (3277054272041652)⟩, ⟨10365,.quadratic (3276985319875823)⟩, ⟨10366,.quadratic (3276926562411565)⟩, ⟨10367,.quadratic (3276857263474141)⟩, ⟨10368,.quadratic (3276794237334155)⟩, ⟨10369,.quadratic (3276725327387329)⟩, ⟨10370,.quadratic (3276666603674330)⟩, ⟨10371,.quadratic (3276597336700748)⟩, ⟨10372,.quadratic (3276528667048259)⟩, ⟨10373,.quadratic (3276459781117205)⟩, ⟨10374,.quadratic (3276401090500302)⟩, ⟨10375,.quadratic (3276331855048596)⟩, ⟨25545,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17952,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17561,.truncation 1⟩, ⟨17952,.neighbor⟩, ⟨18752,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2362 : ℕ → Bool → List Piece
  | 0, true => [⟨10335,.truncation 2⟩, ⟨10336,.quadratic (3277678758615656)⟩, ⟨10337,.quadratic (3277609840976711)⟩, ⟨10338,.quadratic (3277551113627193)⟩, ⟨10339,.quadratic (3277481825353963)⟩, ⟨10340,.quadratic (3277413127322066)⟩, ⟨10341,.quadratic (3277344213418448)⟩, ⟨10342,.quadratic (3277285512890423)⟩, ⟨10343,.quadratic (3277216256002485)⟩, ⟨10344,.quadratic (3277153251466988)⟩, ⟨10345,.quadratic (3277084379625624)⟩, ⟨10346,.quadratic (3277025712795983)⟩, ⟨10347,.quadratic (3276956487788126)⟩, ⟨10348,.quadratic (3276887855816561)⟩, ⟨10349,.quadratic (3276819007971100)⟩, ⟨10350,.quadratic (3276760374195167)⟩, ⟨10351,.quadratic (3276691180627265)⟩, ⟨25537,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17936,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17545,.truncation 1⟩, ⟨17936,.neighbor⟩, ⟨18736,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2363 : ℕ → Bool → List Piece
  | 0, true => [⟨10311,.truncation 2⟩, ⟨10312,.quadratic (3278036871612210)⟩, ⟨10313,.quadratic (3277967992185702)⟩, ⟨10314,.quadratic (3277909321209277)⟩, ⟨10315,.quadratic (3277840075044935)⟩, ⟨10316,.quadratic (3277771414864172)⟩, ⟨10317,.quadratic (3277702539215036)⟩, ⟨10318,.quadratic (3277643895474727)⟩, ⟨10319,.quadratic (3277574680612403)⟩, ⟨10320,.quadratic (3277511697745089)⟩, ⟨10321,.quadratic (3277442864001003)⟩, ⟨10322,.quadratic (3277384253912115)⟩, ⟨10323,.quadratic (3277315070847909)⟩, ⟨10324,.quadratic (3277246476552420)⟩, ⟨10325,.quadratic (3277177666785186)⟩, ⟨10326,.quadratic (3277119089702514)⟩, ⟨10327,.quadratic (3277049937994099)⟩, ⟨25529,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17920,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17529,.truncation 1⟩, ⟨17920,.neighbor⟩, ⟨18720,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2364 : ℕ → Bool → List Piece
  | 0, true => [⟨10287,.truncation 2⟩, ⟨10288,.quadratic (3278394418464843)⟩, ⟨10289,.quadratic (3278325577241995)⟩, ⟨10290,.quadratic (3278266962494554)⟩, ⟨10291,.quadratic (3278197758414640)⟩, ⟨10292,.quadratic (3278129136079968)⟩, ⟨10293,.quadratic (3278060298677618)⟩, ⟨10294,.quadratic (3278001711581609)⟩, ⟨10295,.quadratic (3277932538723412)⟩, ⟨10296,.quadratic (3277869577586634)⟩, ⟨10297,.quadratic (3277800781932034)⟩, ⟨10298,.quadratic (3277742228434817)⟩, ⟨10299,.quadratic (3277673087290307)⟩, ⟨10300,.quadratic (3277604530664312)⟩, ⟨10301,.quadratic (3277535758968565)⟩, ⟨10302,.quadratic (3277477238434061)⟩, ⟨10303,.quadratic (3277408128563838)⟩, ⟨25521,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17904,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17513,.truncation 1⟩, ⟨17904,.neighbor⟩, ⟨18704,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def recipes : List (ℕ → Bool → List Piece) := [runs2357, runs2358, runs2359, runs2360, runs2361, runs2362, runs2363, runs2364]

def endpoint : PackedState := lateProjectedEndpoint% "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/stock-late-batches/2356-to-2364/endpoint.bin"

theorem receipt : plan.scanProjectedLateReads lateProjectedObservation 2356
    LateProjected2348To2356.endpoint recipes=some endpoint := lateStockEq% "LateProjected2356To2364"

theorem verified {n A lo hi : ℕ} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1)) :
    plan.ProjectedState n A lo 2364 endpoint ∧
      ∀ j, 2356<j → j≤2364 → ∃ words : PackedState,
        plan.ProjectedState n A lo j words ∧ lateProjectedObservation j words=true :=
  plan.scanProjectedLateReads_sound receipt (by decide +kernel)
    (by decide) (by decide) large fits band scope side ((LateProjected2348To2356.verified large fits band scope side).1)

end
end OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2356To2364

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2364To2372

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def runs2365 : ℕ → Bool → List Piece
  | 0, true => [⟨10263,.truncation 2⟩, ⟨10264,.quadratic (3278751400577048)⟩, ⟨10265,.quadratic (3278682597549230)⟩, ⟨10266,.quadratic (3278624038893313)⟩, ⟨10267,.quadratic (3278554876875228)⟩, ⟨10268,.quadratic (3278486292382645)⟩, ⟨10269,.quadratic (3278417493219391)⟩, ⟨10270,.quadratic (3278358962623154)⟩, ⟨10271,.quadratic (3278289831744307)⟩, ⟨10272,.quadratic (3278226892393871)⟩, ⟨10273,.quadratic (3278158134819626)⟩, ⟨10274,.quadratic (3278099637772093)⟩, ⟨10275,.quadratic (3278030538524356)⟩, ⟨10276,.quadratic (3277962019564803)⟩, ⟨10277,.quadratic (3277893285933767)⟩, ⟨10278,.quadratic (3277834821804175)⟩, ⟨10279,.quadratic (3277765753749419)⟩, ⟨25513,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17888,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17497,.truncation 1⟩, ⟨17888,.neighbor⟩, ⟨18688,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2366 : ℕ → Bool → List Piece
  | 0, true => [⟨10239,.truncation 2⟩, ⟨10240,.quadratic (3279107819358341)⟩, ⟨10241,.quadratic (3279039054518121)⟩, ⟨10242,.quadratic (3278980551812357)⟩, ⟨10243,.quadratic (3278911431831729)⟩, ⟨10244,.quadratic (3278842885173790)⟩, ⟨10245,.quadratic (3278774124240221)⟩, ⟨10246,.quadratic (3278715649998074)⟩, ⟨10247,.quadratic (3278646561075403)⟩, ⟨10248,.quadratic (3278583643570598)⟩, ⟨10249,.quadratic (3278514924070185)⟩, ⟨10250,.quadratic (3278456483331346)⟩, ⟨10251,.quadratic (3278387425957507)⟩, ⟨10252,.quadratic (3278318944658997)⟩, ⟨10253,.quadratic (3278250249084131)⟩, ⟨10254,.quadratic (3278191841213939)⟩, ⟨10255,.quadratic (3278122814950817)⟩, ⟨25505,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17872,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17481,.truncation 1⟩, ⟨17872,.neighbor⟩, ⟨18672,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2367 : ℕ → Bool → List Piece
  | 0, true => [⟨10215,.truncation 2⟩, ⟨10216,.quadratic (3279463676206640)⟩, ⟨10217,.quadratic (3279394949543596)⟩, ⟨10218,.quadratic (3279336502648218)⟩, ⟨10219,.quadratic (3279267424680958)⟩, ⟨10220,.quadratic (3279198915850842)⟩, ⟨10221,.quadratic (3279130193138939)⟩, ⟨10222,.quadratic (3279071775111654)⟩, ⟨10223,.quadratic (3279002728121986)⟩, ⟨10224,.quadratic (3278939832521557)⟩, ⟨10225,.quadratic (3278871151085614)⟩, ⟨10226,.quadratic (3278812766509985)⟩, ⟨10227,.quadratic (3278743750986329)⟩, ⟨10228,.quadratic (3278675307342023)⟩, ⟨10229,.quadratic (3278606649815089)⟩, ⟨10230,.quadratic (3278548298063124)⟩, ⟨10231,.quadratic (3278479313569770)⟩, ⟨25497,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17856,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17465,.truncation 1⟩, ⟨17856,.neighbor⟩, ⟨18656,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2368 : ℕ → Bool → List Piece
  | 0, true => [⟨10191,.truncation 2⟩, ⟨10192,.quadratic (3279818972515399)⟩, ⟨10193,.quadratic (3279750284021386)⟩, ⟨10194,.quadratic (3279691892797289)⟩, ⟨10195,.quadratic (3279622856819625)⟩, ⟨10196,.quadratic (3279554385812012)⟩, ⟨10197,.quadratic (3279485701312138)⟩, ⟨10198,.quadratic (3279427339357921)⟩, ⟨10199,.quadratic (3279358334276589)⟩, ⟨10200,.quadratic (3279295460636237)⟩, ⟨10201,.quadratic (3279226817255541)⟩, ⟨10202,.quadratic (3279168488703046)⟩, ⟨10203,.quadratic (3279099515005847)⟩, ⟨10204,.quadratic (3279031109010332)⟩, ⟨10205,.quadratic (3278962489523677)⟩, ⟨10206,.quadratic (3278904193749034)⟩, ⟨10207,.quadratic (3278835251001286)⟩, ⟨25489,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17840,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17449,.truncation 1⟩, ⟨17840,.neighbor⟩, ⟨18640,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2369 : ℕ → Bool → List Piece
  | 0, true => [⟨10167,.truncation 2⟩, ⟨10168,.quadratic (3280173709677992)⟩, ⟨10169,.quadratic (3280105059343460)⟩, ⟨10170,.quadratic (3280046723655362)⟩, ⟨10171,.quadratic (3279977729642734)⟩, ⟨10172,.quadratic (3279909296449805)⟩, ⟨10173,.quadratic (3279840650150950)⟩, ⟨10174,.quadratic (3279782344128631)⟩, ⟨10175,.quadratic (3279713380931958)⟩, ⟨10176,.quadratic (3279650529307644)⟩, ⟨10177,.quadratic (3279581923973854)⟩, ⟨10178,.quadratic (3279523651302914)⟩, ⟨10179,.quadratic (3279454719408922)⟩, ⟨10180,.quadratic (3279386351056609)⟩, ⟨10181,.quadratic (3279317769599997)⟩, ⟨10182,.quadratic (3279259529661876)⟩, ⟨10183,.quadratic (3279190628636818)⟩, ⟨25481,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17824,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17433,.truncation 1⟩, ⟨17824,.neighbor⟩, ⟨18624,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2370 : ℕ → Bool → List Piece
  | 0, true => [⟨10143,.truncation 2⟩, ⟨10144,.quadratic (3280527889082037)⟩, ⟨10145,.quadratic (3280459276896595)⟩, ⟨10146,.quadratic (3280400996609627)⟩, ⟨10147,.quadratic (3280332044536959)⟩, ⟨10148,.quadratic (3280263649150953)⟩, ⟨10149,.quadratic (3280195041042802)⟩, ⟨10150,.quadratic (3280136790813728)⟩, ⟨10151,.quadratic (3280067869476625)⟩, ⟨10152,.quadratic (3280005039924569)⟩, ⟨10153,.quadratic (3279936472627563)⟩, ⟨10154,.quadratic (3279878255699798)⟩, ⟨10155,.quadratic (3279809365584908)⟩, ⟨10156,.quadratic (3279741034868127)⟩, ⟨10157,.quadratic (3279672491431302)⟩, ⟨10158,.quadratic (3279614307190433)⟩, ⟨10159,.quadratic (3279545447863411)⟩, ⟨25473,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17808,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17417,.truncation 1⟩, ⟨17808,.neighbor⟩, ⟨18608,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2371 : ℕ → Bool → List Piece
  | 0, true => [⟨10119,.truncation 2⟩, ⟨10120,.quadratic (3280881512112058)⟩, ⟨10121,.quadratic (3280812938064456)⟩, ⟨10122,.quadratic (3280754713043962)⟩, ⟨10123,.quadratic (3280685802885552)⟩, ⟨10124,.quadratic (3280617445298919)⟩, ⟨10125,.quadratic (3280548875371014)⟩, ⟨10126,.quadratic (3280490680798330)⟩, ⟨10127,.quadratic (3280421801296196)⟩, ⟨10128,.quadratic (3280358993870399)⟩, ⟨10129,.quadratic (3280290464599904)⟩, ⟨10130,.quadratic (3280232303276293)⟩, ⟨10131,.quadratic (3280163454915480)⟩, ⟨10132,.quadratic (3280095161827010)⟩, ⟨10133,.quadratic (3280026656400368)⟩, ⟨10134,.quadratic (3279968527718413)⟩, ⟨10135,.quadratic (3279899710065562)⟩, ⟨25465,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17792,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17401,.truncation 1⟩, ⟨17792,.neighbor⟩, ⟨18592,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2372 : ℕ → Bool → List Piece
  | 0, true => [⟨10095,.truncation 2⟩, ⟨10096,.quadratic (3281234580146164)⟩, ⟨10097,.quadratic (3281166044225738)⟩, ⟨10098,.quadratic (3281107874342001)⟩, ⟨10099,.quadratic (3281039006072907)⟩, ⟨10100,.quadratic (3280970686277564)⟩, ⟨10101,.quadratic (3280902154518259)⟩, ⟨10102,.quadratic (3280844015464138)⟩, ⟨10103,.quadratic (3280775177771120)⟩, ⟨10104,.quadratic (3280712392524459)⟩, ⟨10105,.quadratic (3280643901268920)⟩, ⟨10106,.quadratic (3280585795412864)⟩, ⟨10107,.quadratic (3280516988780812)⟩, ⟨10108,.quadratic (3280448733313770)⟩, ⟨10109,.quadratic (3280380265887095)⟩, ⟨10110,.quadratic (3280322192629443)⟩, ⟨10111,.quadratic (3280253416626263)⟩, ⟨25457,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17776,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17385,.truncation 1⟩, ⟨17776,.neighbor⟩, ⟨18576,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def recipes : List (ℕ → Bool → List Piece) := [runs2365, runs2366, runs2367, runs2368, runs2369, runs2370, runs2371, runs2372]

def endpoint : PackedState := lateProjectedEndpoint% "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/stock-late-batches/2364-to-2372/endpoint.bin"

theorem receipt : plan.scanProjectedLateReads lateProjectedObservation 2364
    LateProjected2356To2364.endpoint recipes=some endpoint := lateStockEq% "LateProjected2364To2372"

theorem verified {n A lo hi : ℕ} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1)) :
    plan.ProjectedState n A lo 2372 endpoint ∧
      ∀ j, 2364<j → j≤2372 → ∃ words : PackedState,
        plan.ProjectedState n A lo j words ∧ lateProjectedObservation j words=true :=
  plan.scanProjectedLateReads_sound receipt (by decide +kernel)
    (by decide) (by decide) large fits band scope side ((LateProjected2356To2364.verified large fits band scope side).1)

end
end OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2364To2372

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2372To2380

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def runs2373 : ℕ → Bool → List Piece
  | 0, true => [⟨10071,.truncation 2⟩, ⟨10072,.quadratic (3281587094563453)⟩, ⟨10073,.quadratic (3281518596759567)⟩, ⟨10074,.quadratic (3281460481881863)⟩, ⟨10075,.quadratic (3281391655474887)⟩, ⟨10076,.quadratic (3281323373460700)⟩, ⟨10077,.quadratic (3281254879857580)⟩, ⟨10078,.quadratic (3281196796185879)⟩, ⟨10079,.quadratic (3281128000276271)⟩, ⟨10080,.quadratic (3281065237262912)⟩, ⟨10081,.quadratic (3280996784013198)⟩, ⟨10082,.quadratic (3280938733489500)⟩, ⟨10083,.quadratic (3280869968561786)⟩, ⟨10084,.quadratic (3280801750707425)⟩, ⟨10085,.quadratic (3280733321268624)⟩, ⟨10086,.quadratic (3280675303296625)⟩, ⟨10087,.quadratic (3280606568917217)⟩, ⟨25449,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17760,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17369,.truncation 1⟩, ⟨17760,.neighbor⟩, ⟨18560,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2374 : ℕ → Bool → List Piece
  | 0, true => [⟨10047,.truncation 2⟩, ⟨10048,.quadratic (3281939056736307)⟩, ⟨10049,.quadratic (3281870597036939)⟩, ⟨10050,.quadratic (3281812537033931)⟩, ⟨10051,.quadratic (3281743752461498)⟩, ⟨10052,.quadratic (3281675508220232)⟩, ⟨10053,.quadratic (3281607052762248)⟩, ⟨10054,.quadratic (3281549024341236)⟩, ⟨10055,.quadratic (3281480270189241)⟩, ⟨10056,.quadratic (3281417529461132)⟩, ⟨10057,.quadratic (3281349114205565)⟩, ⟨10058,.quadratic (3281291118877272)⟩, ⟨10059,.quadratic (3281222395625835)⟩, ⟨10060,.quadratic (3281154215374842)⟩, ⟨10061,.quadratic (3281085823912644)⟩, ⟨10062,.quadratic (3281027861094115)⟩, ⟨10063,.quadratic (3280959168314375)⟩, ⟨25441,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17744,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17353,.truncation 1⟩, ⟨17744,.neighbor⟩, ⟨18544,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2375 : ℕ → Bool → List Piece
  | 0, true => [⟨10023,.truncation 2⟩, ⟨10024,.quadratic (3282290468030642)⟩, ⟨10025,.quadratic (3282222046423290)⟩, ⟨10026,.quadratic (3282164041170983)⟩, ⟨10027,.quadratic (3282095298407874)⟩, ⟨10028,.quadratic (3282027091930747)⟩, ⟨10029,.quadratic (3281958674606278)⟩, ⟨10030,.quadratic (3281900701298928)⟩, ⟨10031,.quadratic (3281831988876858)⟩, ⟨10032,.quadratic (3281769270483718)⟩, ⟨10033,.quadratic (3281700893209730)⟩, ⟨10034,.quadratic (3281642952944343)⟩, ⟨10035,.quadratic (3281574271344201)⟩, ⟨10036,.quadratic (3281506128690066)⟩, ⟨10037,.quadratic (3281437775194720)⟩, ⟨10038,.quadratic (3281379867394475)⟩, ⟨10039,.quadratic (3281311216187039)⟩, ⟨25433,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17728,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17337,.truncation 1⟩, ⟨17728,.neighbor⟩, ⟨18528,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2376 : ℕ → Bool → List Piece
  | 0, true => [⟨9999,.truncation 2⟩, ⟨10000,.quadratic (3282641329816819)⟩, ⟨10001,.quadratic (3282572946290034)⟩, ⟨10002,.quadratic (3282514995660926)⟩, ⟨10003,.quadratic (3282446294677391)⟩, ⟨10004,.quadratic (3282378125952435)⟩, ⟨10005,.quadratic (3282309746747780)⟩, ⟨10006,.quadratic (3282251828421693)⟩, ⟨10007,.quadratic (3282183157702481)⟩, ⟨10008,.quadratic (3282120461697999)⟩, ⟨10009,.quadratic (3282052122394917)⟩, ⟨10010,.quadratic (3281994237061407)⟩, ⟨10011,.quadratic (3281925597085191)⟩, ⟨10012,.quadratic (3281857492017240)⟩, ⟨10013,.quadratic (3281789176475209)⟩, ⟨10014,.quadratic (3281731323559591)⟩, ⟨10015,.quadratic (3281662713897944)⟩, ⟨25425,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17712,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26225,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17321,.truncation 1⟩, ⟨17712,.neighbor⟩, ⟨18512,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27025,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2377 : ℕ → Bool → List Piece
  | 0, true => [⟨9975,.truncation 2⟩, ⟨9976,.quadratic (3282991643454272)⟩, ⟨9977,.quadratic (3282923297684430)⟩, ⟨9978,.quadratic (3282865401860645)⟩, ⟨9979,.quadratic (3282796742629476)⟩, ⟨9980,.quadratic (3282728611648222)⟩, ⟨9981,.quadratic (3282660270551463)⟩, ⟨9982,.quadratic (3282602407077343)⟩, ⟨9983,.quadratic (3282533778033286)⟩, ⟨9984,.quadratic (3282471104468198)⟩, ⟨9985,.quadratic (3282402803122377)⟩, ⟨9986,.quadratic (3282344972584941)⟩, ⟨9987,.quadratic (3282276374204619)⟩, ⟨9988,.quadratic (3282208306712676)⟩, ⟨9989,.quadratic (3282140029112693)⟩, ⟨9990,.quadratic (3282082230951976)⟩, ⟨9991,.quadratic (3282013662809468)⟩, ⟨25417,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17696,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26217,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17305,.truncation 1⟩, ⟨17696,.neighbor⟩, ⟨18496,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27017,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2378 : ℕ → Bool → List Piece
  | 0, true => [⟨9951,.truncation 2⟩, ⟨9952,.quadratic (3283341410297935)⟩, ⟨9953,.quadratic (3283273102193929)⟩, ⟨9954,.quadratic (3283215261133460)⟩, ⟨9955,.quadratic (3283146643627277)⟩, ⟨9956,.quadratic (3283078550379889)⟩, ⟨9957,.quadratic (3283010247376242)⟩, ⟨9958,.quadratic (3282952438621575)⟩, ⟨9959,.quadratic (3282883851224470)⟩, ⟨9960,.quadratic (3282821200146799)⟩, ⟨9961,.quadratic (3282752936745694)⟩, ⟨9962,.quadratic (3282695160875610)⟩, ⟨9963,.quadratic (3282626604064354)⟩, ⟨9964,.quadratic (3282558574140414)⟩, ⟨9965,.quadratic (3282490334469238)⟩, ⟨9966,.quadratic (3282432590932404)⟩, ⟨9967,.quadratic (3282364064281408)⟩, ⟨25409,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17680,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26209,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17289,.truncation 1⟩, ⟨17680,.neighbor⟩, ⟨18480,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27009,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2379 : ℕ → Bool → List Piece
  | 0, true => [⟨9927,.truncation 2⟩, ⟨9928,.quadratic (3283690631704887)⟩, ⟨9929,.quadratic (3283622361260636)⟩, ⟨9930,.quadratic (3283564574833404)⟩, ⟨9931,.quadratic (3283495999023626)⟩, ⟨9932,.quadratic (3283427943497947)⟩, ⟨9933,.quadratic (3283359678573069)⟩, ⟨9934,.quadratic (3283301924407691)⟩, ⟨9935,.quadratic (3283233378629783)⟩, ⟨9936,.quadratic (3283170750089516)⟩, ⟨9937,.quadratic (3283102524621496)⟩, ⟨9938,.quadratic (3283044803287245)⟩, ⟨9939,.quadratic (3282976288017795)⟩, ⟨9940,.quadratic (3282908295651302)⟩, ⟨9941,.quadratic (3282840093894938)⟩, ⟨9942,.quadratic (3282782404852493)⟩, ⟨9943,.quadratic (3282713919665749)⟩, ⟨25401,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17664,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26201,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17273,.truncation 1⟩, ⟨17664,.neighbor⟩, ⟨18464,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨27001,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2380 : ℕ → Bool → List Piece
  | 0, true => [⟨9903,.truncation 2⟩, ⟨9904,.quadratic (3284039309026263)⟩, ⟨9905,.quadratic (3283971076233982)⟩, ⟨9906,.quadratic (3283913344310878)⟩, ⟨9907,.quadratic (3283844810168656)⟩, ⟨9908,.quadratic (3283776792353300)⟩, ⟨9909,.quadratic (3283708565492814)⟩, ⟨9910,.quadratic (3283650865789135)⟩, ⟨9911,.quadratic (3283582361602935)⟩, ⟨9912,.quadratic (3283519755648109)⟩, ⟨9913,.quadratic (3283451568097865)⟩, ⟨9914,.quadratic (3283393901172200)⟩, ⟨9915,.quadratic (3283325427416568)⟩, ⟨9916,.quadratic (3283257472596107)⟩, ⟨9917,.quadratic (3283189308740529)⟩, ⟨9918,.quadratic (3283131674061136)⟩, ⟨9919,.quadratic (3283063230311107)⟩, ⟨25393,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17648,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26193,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17257,.truncation 1⟩, ⟨17648,.neighbor⟩, ⟨18448,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26993,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def recipes : List (ℕ → Bool → List Piece) := [runs2373, runs2374, runs2375, runs2376, runs2377, runs2378, runs2379, runs2380]

def endpoint : PackedState := lateProjectedEndpoint% "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/stock-late-batches/2372-to-2380/endpoint.bin"

theorem receipt : plan.scanProjectedLateReads lateProjectedObservation 2372
    LateProjected2364To2372.endpoint recipes=some endpoint := lateStockEq% "LateProjected2372To2380"

theorem verified {n A lo hi : ℕ} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1)) :
    plan.ProjectedState n A lo 2380 endpoint ∧
      ∀ j, 2372<j → j≤2380 → ∃ words : PackedState,
        plan.ProjectedState n A lo j words ∧ lateProjectedObservation j words=true :=
  plan.scanProjectedLateReads_sound receipt (by decide +kernel)
    (by decide) (by decide) large fits band scope side ((LateProjected2364To2372.verified large fits band scope side).1)

end
end OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2372To2380

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2380To2388

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def runs2381 : ℕ → Bool → List Piece
  | 0, true => [⟨9879,.truncation 2⟩, ⟨9880,.quadratic (3284387443606074)⟩, ⟨9881,.quadratic (3284319248459367)⟩, ⟨9882,.quadratic (3284261570911370)⟩, ⟨9883,.quadratic (3284193078408302)⟩, ⟨9884,.quadratic (3284125098292731)⟩, ⟨9885,.quadratic (3284056909482731)⟩, ⟨9886,.quadratic (3283999264113812)⟩, ⟨9887,.quadratic (3283930801491528)⟩, ⟨9888,.quadratic (3283868218168776)⟩, ⟨9889,.quadratic (3283800068521269)⟩, ⟨9890,.quadratic (3283742455874674)⟩, ⟨9891,.quadratic (3283674023603941)⟩, ⟨9892,.quadratic (3283606106319026)⟩, ⟨9893,.quadratic (3283537980351092)⟩, ⟨9894,.quadratic (3283480399909720)⟩, ⟨9895,.quadratic (3283411997570001)⟩, ⟨25385,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17632,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26185,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17241,.truncation 1⟩, ⟨17632,.neighbor⟩, ⟨18432,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26985,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2382 : ℕ → Bool → List Piece
  | 0, true => [⟨9855,.truncation 2⟩, ⟨9856,.quadratic (3284735036787951)⟩, ⟨9857,.quadratic (3284666879281566)⟩, ⟨9858,.quadratic (3284609255985144)⟩, ⟨9859,.quadratic (3284540805092231)⟩, ⟨9860,.quadratic (3284472862661760)⟩, ⟨9861,.quadratic (3284404711885208)⟩, ⟨9862,.quadratic (3284347120722538)⟩, ⟨9863,.quadratic (3284278699634276)⟩, ⟨9864,.quadratic (3284216138990525)⟩, ⟨9865,.quadratic (3284148027232311)⟩, ⟨9866,.quadratic (3284090468739841)⟩, ⟨9867,.quadratic (3284022077926921)⟩, ⟨9868,.quadratic (3283954198166094)⟩, ⟨9869,.quadratic (3283886110070530)⟩, ⟨9870,.quadratic (3283828583739936)⟩, ⟨9871,.quadratic (3283760222781216)⟩, ⟨25377,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17616,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26177,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17225,.truncation 1⟩, ⟨17616,.neighbor⟩, ⟨18416,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26977,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2383 : ℕ → Bool → List Piece
  | 0, true => [⟨9831,.truncation 2⟩, ⟨9832,.quadratic (3285082089912694)⟩, ⟨9833,.quadratic (3285013970039116)⟩, ⟨9834,.quadratic (3284956400866100)⟩, ⟨9835,.quadratic (3284887991554213)⟩, ⟨9836,.quadratic (3284820086796027)⟩, ⟨9837,.quadratic (3284751974037597)⟩, ⟨9838,.quadratic (3284694436957975)⟩, ⟨9839,.quadratic (3284626057375702)⟩, ⟨9840,.quadratic (3284563519457809)⟩, ⟨9841,.quadratic (3284495445573377)⟩, ⟨9842,.quadratic (3284437941108648)⟩, ⟨9843,.quadratic (3284369591724225)⟩, ⟨9844,.quadratic (3284301749473288)⟩, ⟨9845,.quadratic (3284233699234091)⟩, ⟨9846,.quadratic (3284176226888807)⟩, ⟨9847,.quadratic (3284107907283279)⟩, ⟨25369,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17600,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26169,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17209,.truncation 1⟩, ⟨17600,.neighbor⟩, ⟨18400,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26969,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2384 : ℕ → Bool → List Piece
  | 0, true => [⟨9807,.truncation 2⟩, ⟨9808,.quadratic (3285428604312439)⟩, ⟨9809,.quadratic (3285360522064322)⟩, ⟨9810,.quadratic (3285303006891357)⟩, ⟨9811,.quadratic (3285234639131102)⟩, ⟨9812,.quadratic (3285166772033128)⟩, ⟨9813,.quadratic (3285098697277534)⟩, ⟨9814,.quadratic (3285041214155781)⟩, ⟨9815,.quadratic (3284972876049811)⟩, ⟨9816,.quadratic (3284910360901243)⟩, ⟨9817,.quadratic (3284842324874204)⟩, ⟨9818,.quadratic (3284784874313106)⟩, ⟨9819,.quadratic (3284716566328745)⟩, ⟨9820,.quadratic (3284648761576539)⟩, ⟨9821,.quadratic (3284580749179493)⟩, ⟨9822,.quadratic (3284523330695725)⟩, ⟨9823,.quadratic (3284455052414925)⟩, ⟨25361,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17584,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26161,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17193,.truncation 1⟩, ⟨17584,.neighbor⟩, ⟨18384,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26961,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2385 : ℕ → Bool → List Piece
  | 0, true => [⟨9783,.truncation 2⟩, ⟨9784,.quadratic (3285774581320698)⟩, ⟨9785,.quadratic (3285706536691978)⟩, ⟨9786,.quadratic (3285649075395416)⟩, ⟨9787,.quadratic (3285580749157206)⟩, ⟨9788,.quadratic (3285512919704469)⟩, ⟨9789,.quadratic (3285444882934892)⟩, ⟨9790,.quadratic (3285387453648619)⟩, ⟨9791,.quadratic (3285319156988437)⟩, ⟨9792,.quadratic (3285256664654213)⟩, ⟨9793,.quadratic (3285188666469062)⟩, ⟨9794,.quadratic (3285131269687113)⟩, ⟨9795,.quadratic (3285063003073693)⟩, ⟨9796,.quadratic (3284995235806830)⟩, ⟨9797,.quadratic (3284927261236172)⟩, ⟨9798,.quadratic (3284869896490850)⟩, ⟨9799,.quadratic (3284801659505399)⟩, ⟨25353,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17568,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26153,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17177,.truncation 1⟩, ⟨17568,.neighbor⟩, ⟨18368,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26953,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2386 : ℕ → Bool → List Piece
  | 0, true => [⟨9759,.truncation 2⟩, ⟨9760,.quadratic (3286120022265643)⟩, ⟨9761,.quadratic (3286052015249689)⟩, ⟨9762,.quadratic (3285994607707087)⟩, ⟨9763,.quadratic (3285926322960384)⟩, ⟨9764,.quadratic (3285858531138517)⟩, ⟨9765,.quadratic (3285790532336510)⟩, ⟨9766,.quadratic (3285733156762699)⟩, ⟨9767,.quadratic (3285664901519108)⟩, ⟨9768,.quadratic (3285602432044853)⟩, ⟨9769,.quadratic (3285534471686311)⟩, ⟨9770,.quadratic (3285477128561362)⟩, ⟨9771,.quadratic (3285408903289430)⟩, ⟨9772,.quadratic (3285341173493780)⟩, ⟨9773,.quadratic (3285273236732337)⟩, ⟨9774,.quadratic (3285215925601832)⟩, ⟨9775,.quadratic (3285147729881953)⟩, ⟨25345,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17552,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26145,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17552,.neighbor⟩, ⟨18352,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26945,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2387 : ℕ → Bool → List Piece
  | 0, true => [⟨9735,.truncation 2⟩, ⟨9736,.quadratic (3286464928472154)⟩, ⟨9737,.quadratic (3286396959061351)⟩, ⟨9738,.quadratic (3286339605148443)⟩, ⟨9739,.quadratic (3286271361861681)⟩, ⟨9740,.quadratic (3286203607658711)⟩, ⟨9741,.quadratic (3286135646807959)⟩, ⟨9742,.quadratic (3286078324827035)⟩, ⟨9743,.quadratic (3286010110969866)⟩, ⟨9744,.quadratic (3285947664397578)⟩, ⟨9745,.quadratic (3285879741848295)⟩, ⟨9746,.quadratic (3285822452257897)⟩, ⟨9747,.quadratic (3285754268296291)⟩, ⟨9748,.quadratic (3285686575958763)⟩, ⟨9749,.quadratic (3285618676989316)⟩, ⟨9750,.quadratic (3285561419354509)⟩, ⟨9751,.quadratic (3285493264871289)⟩, ⟨25337,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17536,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26137,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17536,.neighbor⟩, ⟨18336,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26937,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2388 : ℕ → Bool → List Piece
  | 0, true => [⟨9711,.truncation 2⟩, ⟨9712,.quadratic (3286809301257354)⟩, ⟨9713,.quadratic (3286741369445508)⟩, ⟨9714,.quadratic (3286684069044777)⟩, ⟨9715,.quadratic (3286615867187911)⟩, ⟨9716,.quadratic (3286548150590075)⟩, ⟨9717,.quadratic (3286480227672463)⟩, ⟨9718,.quadratic (3286422959160300)⟩, ⟨9719,.quadratic (3286354786658705)⟩, ⟨9720,.quadratic (3286292363030776)⟩, ⟨9721,.quadratic (3286224478273231)⟩, ⟨9722,.quadratic (3286167242096742)⟩, ⟨9723,.quadratic (3286099099416056)⟩, ⟨9724,.quadratic (3286031444525628)⟩, ⟨9725,.quadratic (3285963583332359)⟩, ⟨9726,.quadratic (3285906379071153)⟩, ⟨9727,.quadratic (3285838265794458)⟩, ⟨25329,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17520,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26129,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17520,.neighbor⟩, ⟨18320,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26929,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def recipes : List (ℕ → Bool → List Piece) := [runs2381, runs2382, runs2383, runs2384, runs2385, runs2386, runs2387, runs2388]

def endpoint : PackedState := lateProjectedEndpoint% "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/stock-late-batches/2380-to-2388/endpoint.bin"

theorem receipt : plan.scanProjectedLateReads lateProjectedObservation 2380
    LateProjected2372To2380.endpoint recipes=some endpoint := lateStockEq% "LateProjected2380To2388"

theorem verified {n A lo hi : ℕ} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1)) :
    plan.ProjectedState n A lo 2388 endpoint ∧
      ∀ j, 2380<j → j≤2388 → ∃ words : PackedState,
        plan.ProjectedState n A lo j words ∧ lateProjectedObservation j words=true :=
  plan.scanProjectedLateReads_sound receipt (by decide +kernel)
    (by decide) (by decide) large fits band scope side ((LateProjected2372To2380.verified large fits band scope side).1)

end
end OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2380To2388

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2388To2396

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def runs2389 : ℕ → Bool → List Piece
  | 0, true => [⟨9687,.truncation 2⟩, ⟨9688,.quadratic (3287153141943529)⟩, ⟨9689,.quadratic (3287085247722647)⟩, ⟨9690,.quadratic (3287028000712013)⟩, ⟨9691,.quadratic (3286959840253483)⟩, ⟨9692,.quadratic (3286892161244066)⟩, ⟨9693,.quadratic (3286824276240635)⟩, ⟨9694,.quadratic (3286767061079280)⟩, ⟨9695,.quadratic (3286698929902917)⟩, ⟨9696,.quadratic (3286636529263751)⟩, ⟨9697,.quadratic (3286568682280946)⟩, ⟨9698,.quadratic (3286511499399211)⟩, ⟨9699,.quadratic (3286443397968543)⟩, ⟨9700,.quadratic (3286375780509432)⟩, ⟨9701,.quadratic (3286307957073211)⟩, ⟨9702,.quadratic (3286250806064456)⟩, ⟨9703,.quadratic (3286182733964366)⟩, ⟨25321,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17504,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26121,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17504,.neighbor⟩, ⟨18304,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26921,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2390 : ℕ → Bool → List Piece
  | 0, true => [⟨9663,.truncation 2⟩, ⟨9664,.quadratic (3287496451840549)⟩, ⟨9665,.quadratic (3287428595202390)⟩, ⟨9666,.quadratic (3287371401461989)⟩, ⟨9667,.quadratic (3287303282371002)⟩, ⟨9668,.quadratic (3287235640936926)⟩, ⟨9669,.quadratic (3287167793830250)⟩, ⟨9670,.quadratic (3287110631899301)⟩, ⟨9671,.quadratic (3287042542017872)⟩, ⟨9672,.quadratic (3286980164409361)⟩, ⟨9673,.quadratic (3286912355182259)⟩, ⟨9674,.quadratic (3286855225474525)⟩, ⟨9675,.quadratic (3286787165263529)⟩, ⟨9676,.quadratic (3286719585221303)⟩, ⟨9677,.quadratic (3286651799525273)⟩, ⟨9678,.quadratic (3286594701650942)⟩, ⟨9679,.quadratic (3286526670697354)⟩, ⟨25313,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17488,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26113,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17488,.neighbor⟩, ⟨18288,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26913,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2391 : ℕ → Bool → List Piece
  | 0, true => [⟨9639,.truncation 2⟩, ⟨9640,.quadratic (3287839232257557)⟩, ⟨9641,.quadratic (3287771413194496)⟩, ⟨9642,.quadratic (3287714272606351)⟩, ⟨9643,.quadratic (3287646194852450)⟩, ⟨9644,.quadratic (3287578590979015)⟩, ⟨9645,.quadratic (3287510781749073)⟩, ⟨9646,.quadratic (3287453672931130)⟩, ⟨9647,.quadratic (3287385624313808)⟩, ⟨9648,.quadratic (3287323269776467)⟩, ⟨9649,.quadratic (3287255498286617)⟩, ⟨9650,.quadratic (3287198421633421)⟩, ⟨9651,.quadratic (3287130402611521)⟩, ⟨9652,.quadratic (3287062859972947)⟩, ⟨9653,.quadratic (3286995111998645)⟩, ⟨9654,.quadratic (3286938067140294)⟩, ⟨9655,.quadratic (3286870077303408)⟩, ⟨25305,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17472,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26105,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17472,.neighbor⟩, ⟨18272,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26905,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2392 : ℕ → Bool → List Piece
  | 0, true => [⟨9615,.truncation 2⟩, ⟨9616,.quadratic (3288181484501176)⟩, ⟨9617,.quadratic (3288113703006074)⟩, ⟨9618,.quadratic (3288056615452570)⟩, ⟨9619,.quadratic (3287988579004838)⟩, ⟨9620,.quadratic (3287921012675540)⟩, ⟨9621,.quadratic (3287853241302785)⟩, ⟨9622,.quadratic (3287796185478311)⟩, ⟨9623,.quadratic (3287728178093296)⟩, ⟨9624,.quadratic (3287665846668632)⟩, ⟨9625,.quadratic (3287598112897681)⟩, ⟨9626,.quadratic (3287541089183311)⟩, ⟨9627,.quadratic (3287473111320788)⟩, ⟨9628,.quadratic (3287405606071027)⟩, ⟨9629,.quadratic (3287337895799038)⟩, ⟨9630,.quadratic (3287280903838541)⟩, ⟨9631,.quadratic (3287212955087161)⟩, ⟨25297,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17456,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26097,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17456,.neighbor⟩, ⟨18256,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26897,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2393 : ℕ → Bool → List Piece
  | 0, true => [⟨9591,.truncation 2⟩, ⟨9592,.quadratic (3288523209872190)⟩, ⟨9593,.quadratic (3288455465937216)⟩, ⟨9594,.quadratic (3288398431300122)⟩, ⟨9595,.quadratic (3288330436126229)⟩, ⟨9596,.quadratic (3288262907325239)⟩, ⟨9597,.quadratic (3288195173790101)⟩, ⟨9598,.quadratic (3288138170843418)⟩, ⟨9599,.quadratic (3288070204660894)⟩, ⟨9600,.quadratic (3288007896390709)⟩, ⟨9601,.quadratic (3287940200319758)⟩, ⟨9602,.quadratic (3287883229426093)⟩, ⟨9603,.quadratic (3287815292691541)⟩, ⟨9604,.quadratic (3287747824814133)⟩, ⟨9605,.quadratic (3287680152224940)⟩, ⟨9606,.quadratic (3287623213044320)⟩, ⟨9607,.quadratic (3287555305348369)⟩, ⟨25289,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17440,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26089,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17440,.neighbor⟩, ⟨18240,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26889,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2394 : ℕ → Bool → List Piece
  | 0, true => [⟨9567,.truncation 2⟩, ⟨9568,.quadratic (3288864409662957)⟩, ⟨9569,.quadratic (3288796703280876)⟩, ⟨9570,.quadratic (3288739721443731)⟩, ⟨9571,.quadratic (3288671767513619)⟩, ⟨9572,.quadratic (3288604276227060)⟩, ⟨9573,.quadratic (3288536580510848)⟩, ⟨9574,.quadratic (3288479630325069)⟩, ⟨9575,.quadratic (3288411705313360)⟩, ⟨9576,.quadratic (3288349420235592)⟩, ⟨9577,.quadratic (3288281761844283)⟩, ⟨9578,.quadratic (3288224843654112)⟩, ⟨9579,.quadratic (3288156948016956)⟩, ⟨9580,.quadratic (3288089517498548)⟩, ⟨9581,.quadratic (3288021882574696)⟩, ⟨9582,.quadratic (3287964996060037)⟩, ⟨9583,.quadratic (3287897129389014)⟩, ⟨25281,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17424,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26081,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17424,.neighbor⟩, ⟨18224,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26881,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2395 : ℕ → Bool → List Piece
  | 0, true => [⟨9543,.truncation 2⟩, ⟨9544,.quadratic (3289205085167093)⟩, ⟨9545,.quadratic (3289137416331959)⟩, ⟨9546,.quadratic (3289080487178040)⟩, ⟨9547,.quadratic (3289012574460176)⟩, ⟨9548,.quadratic (3288945120670938)⟩, ⟨9549,.quadratic (3288877462753288)⟩, ⟨9550,.quadratic (3288820565210682)⟩, ⟨9551,.quadratic (3288752681338472)⟩, ⟨9552,.quadratic (3288690419493937)⟩, ⟨9553,.quadratic (3288622798764838)⟩, ⟨9554,.quadratic (3288565933162707)⟩, ⟨9555,.quadratic (3288498078592766)⟩, ⟨9556,.quadratic (3288430685418181)⟩, ⟨9557,.quadratic (3288363088139537)⟩, ⟨9558,.quadratic (3288306254172228)⟩, ⟨9559,.quadratic (3288238428495660)⟩, ⟨25273,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17408,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26073,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17408,.neighbor⟩, ⟨18208,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26873,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2396 : ℕ → Bool → List Piece
  | 0, true => [⟨9519,.truncation 2⟩, ⟨9520,.quadratic (3289545237668929)⟩, ⟨9521,.quadratic (3289477606374637)⟩, ⟨9522,.quadratic (3289420729786786)⟩, ⟨9523,.quadratic (3289352858249756)⟩, ⟨9524,.quadratic (3289285441942294)⟩, ⟨9525,.quadratic (3289217821804453)⟩, ⟨9526,.quadratic (3289160976789164)⟩, ⟨9527,.quadratic (3289093134025892)⟩, ⟨9528,.quadratic (3289030895454528)⟩, ⟨9529,.quadratic (3288963312369280)⟩, ⟨9530,.quadratic (3288906499238215)⟩, ⟨9531,.quadratic (3288838685704117)⟩, ⟨9532,.quadratic (3288771329856838)⟩, ⟨9533,.quadratic (3288703770204476)⟩, ⟨9534,.quadratic (3288646988669308)⟩, ⟨9535,.quadratic (3288579203956263)⟩, ⟨25265,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17392,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26065,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17392,.neighbor⟩, ⟨18192,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26865,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def recipes : List (ℕ → Bool → List Piece) := [runs2389, runs2390, runs2391, runs2392, runs2393, runs2394, runs2395, runs2396]

def endpoint : PackedState := lateProjectedEndpoint% "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/stock-late-batches/2388-to-2396/endpoint.bin"

theorem receipt : plan.scanProjectedLateReads lateProjectedObservation 2388
    LateProjected2380To2388.endpoint recipes=some endpoint := lateStockEq% "LateProjected2388To2396"

theorem verified {n A lo hi : ℕ} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1)) :
    plan.ProjectedState n A lo 2396 endpoint ∧
      ∀ j, 2388<j → j≤2396 → ∃ words : PackedState,
        plan.ProjectedState n A lo j words ∧ lateProjectedObservation j words=true :=
  plan.scanProjectedLateReads_sound receipt (by decide +kernel)
    (by decide) (by decide) large fits band scope side ((LateProjected2380To2388.verified large fits band scope side).1)

end
end OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2388To2396

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2396To2400

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

noncomputable section

private def runs2397 : ℕ → Bool → List Piece
  | 0, true => [⟨9495,.truncation 2⟩, ⟨9496,.quadratic (3289884868449704)⟩, ⟨9497,.quadratic (3289817274689257)⟩, ⟨9498,.quadratic (3289760450550667)⟩, ⟨9499,.quadratic (3289692620162928)⟩, ⟨9500,.quadratic (3289625241322616)⟩, ⟨9501,.quadratic (3289557658946214)⟩, ⟨9502,.quadratic (3289500866341960)⟩, ⟨9503,.quadratic (3289433064656692)⟩, ⟨9504,.quadratic (3289370849396839)⟩, ⟨9505,.quadratic (3289303303936947)⟩, ⟨9506,.quadratic (3289246543160303)⟩, ⟨9507,.quadratic (3289178770630976)⟩, ⟨9508,.quadratic (3289111452096703)⟩, ⟨9509,.quadratic (3289043930052814)⟩, ⟨9510,.quadratic (3288987200832850)⟩, ⟨9511,.quadratic (3288919457053177)⟩, ⟨25257,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17376,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26057,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨17376,.neighbor⟩, ⟨18176,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26857,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2398 : ℕ → Bool → List Piece
  | 0, true => [⟨9471,.truncation 2⟩, ⟨9472,.quadratic (3290223978785106)⟩, ⟨9473,.quadratic (3290156422553440)⟩, ⟨9474,.quadratic (3290099650748315)⟩, ⟨9475,.quadratic (3290031861478438)⟩, ⟨9476,.quadratic (3289964520090591)⟩, ⟨9477,.quadratic (3289896975456545)⟩, ⟨9478,.quadratic (3289840235145827)⟩, ⟨9479,.quadratic (3289772474507065)⟩, ⟨9480,.quadratic (3289710282598376)⟩, ⟨9481,.quadratic (3289642774744331)⟩, ⟨9482,.quadratic (3289586066205875)⟩, ⟨9483,.quadratic (3289518334650690)⟩, ⟨9484,.quadratic (3289451053415537)⟩, ⟨9485,.quadratic (3289383568962092)⟩, ⟨9486,.quadratic (3289326891942682)⟩, ⟨9487,.quadratic (3289259189065821)⟩, ⟨25249,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17360,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26049,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18160,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26849,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2399 : ℕ → Bool → List Piece
  | 0, true => [⟨9447,.truncation 2⟩, ⟨9448,.quadratic (3290562569948422)⟩, ⟨9449,.quadratic (3290495051240587)⟩, ⟨9450,.quadratic (3290438331651049)⟩, ⟨9451,.quadratic (3290370583467131)⟩, ⟨9452,.quadratic (3290303279516669)⟩, ⟨9453,.quadratic (3290235772604621)⟩, ⟨9454,.quadratic (3290179084469597)⟩, ⟨9455,.quadratic (3290111364846163)⟩, ⟨9456,.quadratic (3290049196330786)⟩, ⟨9457,.quadratic (3289981726065395)⟩, ⟨9458,.quadratic (3289925069650179)⟩, ⟨9459,.quadratic (3289857379037920)⟩, ⟨9460,.quadratic (3289790135087285)⟩, ⟨9461,.quadratic (3289722688204567)⟩, ⟨9462,.quadratic (3289666063266049)⟩, ⟨9463,.quadratic (3289598401260559)⟩, ⟨25241,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17344,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26041,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18144,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26841,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def runs2400 : ℕ → Bool → List Piece
  | 0, true => [⟨9423,.truncation 2⟩, ⟨9424,.quadratic (3290900643205870)⟩, ⟨9425,.quadratic (3290833162015206)⟩, ⟨9426,.quadratic (3290776494522546)⟩, ⟨9427,.quadratic (3290708787394208)⟩, ⟨9428,.quadratic (3290641520868369)⟩, ⟨9429,.quadratic (3290574051660252)⟩, ⟨9430,.quadratic (3290517415586853)⟩, ⟨9431,.quadratic (3290449736947314)⟩, ⟨9432,.quadratic (3290387591863638)⟩, ⟨9433,.quadratic (3290320159167136)⟩, ⟨9434,.quadratic (3290263554755745)⟩, ⟨9435,.quadratic (3290195905055487)⟩, ⟨9436,.quadratic (3290128698375767)⟩, ⟨9437,.quadratic (3290061289045214)⟩, ⟨9438,.quadratic (3290004716074443)⟩, ⟨9439,.quadratic (3289937094910094)⟩, ⟨25233,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 0, false => [⟨17328,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 1, true => [⟨26033,.truncation 0⟩, ⟨34048,.fallback⟩]
  | 1, false => [⟨18128,.truncation 1⟩, ⟨34048,.fallback⟩]
  | 2, true => [⟨26833,.truncation 0⟩, ⟨34048,.fallback⟩]
  | _, _ => []

private def recipes : List (ℕ → Bool → List Piece) := [runs2397, runs2398, runs2399, runs2400]

def endpoint : PackedState := lateProjectedEndpoint% "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/stock-late-batches/2396-to-2400/endpoint.bin"

theorem receipt : plan.scanProjectedLateReads lateProjectedObservation 2396
    LateProjected2388To2396.endpoint recipes=some endpoint := lateStockEq% "LateProjected2396To2400"

theorem verified {n A lo hi : ℕ} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1)) :
    plan.ProjectedState n A lo 2400 endpoint ∧
      ∀ j, 2396<j → j≤2400 → ∃ words : PackedState,
        plan.ProjectedState n A lo j words ∧ lateProjectedObservation j words=true :=
  plan.scanProjectedLateReads_sound receipt (by decide +kernel)
    (by decide) (by decide) large fits band scope side ((LateProjected2388To2396.verified large fits band scope side).1)

end
end OppermannP2.HalfTerminalQuadratic.StockContinuation.LateProjected2396To2400

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation

open OrdinaryPackedRuns

noncomputable section

theorem late_projected_covered {n A lo hi j : ℕ} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1))
    (begun : 2336 < j) (within : j ≤ 2400) :
    ∃ words : PackedState, plan.ProjectedState n A lo j words ∧ lateProjectedObservation j words=true := by
  by_cases through2340 : j ≤ 2340
  · exact (LateProjected2336To2340.verified large fits band scope side).2 j begun through2340
  by_cases through2348 : j ≤ 2348
  · exact (LateProjected2340To2348.verified large fits band scope side).2 j (by omega) through2348
  by_cases through2356 : j ≤ 2356
  · exact (LateProjected2348To2356.verified large fits band scope side).2 j (by omega) through2356
  by_cases through2364 : j ≤ 2364
  · exact (LateProjected2356To2364.verified large fits band scope side).2 j (by omega) through2364
  by_cases through2372 : j ≤ 2372
  · exact (LateProjected2364To2372.verified large fits band scope side).2 j (by omega) through2372
  by_cases through2380 : j ≤ 2380
  · exact (LateProjected2372To2380.verified large fits band scope side).2 j (by omega) through2380
  by_cases through2388 : j ≤ 2388
  · exact (LateProjected2380To2388.verified large fits band scope side).2 j (by omega) through2388
  by_cases through2396 : j ≤ 2396
  · exact (LateProjected2388To2396.verified large fits band scope side).2 j (by omega) through2396
  exact (LateProjected2396To2400.verified large fits band scope side).2 j (by omega) within

theorem late_projected_endpoint_sound {n A lo hi : ℕ} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1)) :
    plan.ProjectedState n A lo 2400 LateProjected2396To2400.endpoint :=
  (LateProjected2396To2400.verified large fits band scope side).1

#print axioms late_projected_covered
#print axioms late_projected_endpoint_sound

end
end OppermannP2.HalfTerminalQuadratic.StockContinuation

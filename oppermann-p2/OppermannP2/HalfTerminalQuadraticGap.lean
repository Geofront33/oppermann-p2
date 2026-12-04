import OppermannP2.HalfTerminalQuadraticCenteredCost
import OppermannP2.HalfTerminalQuadraticLattice
import OppermannP2.HalfTerminalQuadraticPackedBatch

/-! Reduce the intermediate terminal band to its actual per-row price words. -/

namespace OppermannP2.HalfTerminalQuadratic.Gap

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Cutpoints (edge)
open HalfJoint (grossWord localFee «width»)
open HalfGreaves (peakWeight)
open Greaves (score)
open LegendreP2.Joint (marked)
open SievePointwise (halfSupport)
open private lt_edge from LegendreP2.JointWindow
open private physical_bucket score_members from OppermannP2.HalfTerminalQuadraticRowCost

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 35000

def rowLo (i : Fin 327) : ℕ := 29504+4*i.val

def rowHi (i : Fin 327) : ℕ := 29504+4*(i.val+1)

private def candidates : Array ℕ := #[
  550298183863, 550301939847, 550305694279, 550309448063, 550313200229,
  550316951409, 550320701207, 550324450199, 550328197537, 550331944324,
  550335689299, 550339433788, 550343176489, 550346918626, 550350658982,
  550354398896, 550358137108, 550361874610, 550365610407, 550369345506,
  550373079071, 550376811966, 550380543115, 550384273755, 550388002678,
  550391731004, 550395457691, 550399183669, 550402907967, 550406631610,
  550410353582, 550414074957, 550417794721, 550421513934, 550425231294,
  550428948199, 550432663228, 550436377808, 550440090770, 550443803007,
  550447513449, 550451223397, 550454931832, 550458639421, 550462345279,
  550466050750, 550469754416, 550473457663, 550477159037, 550480859895,
  550484559019, 550488257610, 550491954652, 550495650822, 550499345334,
  550503039477, 550506731812, 550510423693, 550514113738, 550517803194,
  550521491166, 550525178256, 550528863936, 550532548796, 550536232139,
  550539914829, 550543595975, 550547276365, 550550955215, 550554633415,
  550558310026, 550561985989, 550565660305, 550569333953, 550573005970,
  550576677405, 550580347241, 550584016311, 550587683884, 550591350946,
  550595016116, 550598680780, 550602343899, 550606006285, 550609667230,
  550613327402, 550616985937, 550620643949, 550624300285, 550627956032,
  550631610107, 550635263615, 550638915577, 550642566927, 550646216474,
  550649865487, 550653512986, 550657159798, 550660804909, 550664449507,
  550668092624, 550671734851, 550675375710, 550679015852, 550682654413,
  550686292408, 550689928759, 550693564478, 550697198448, 550700832039,
  550704464057, 550708095208, 550711724842, 550715353980, 550718981426,
  550722608225, 550726233555, 550729858206, 550733481187, 550737103614,
  550740724333, 550744344544, 550747963224, 550751581290, 550755197814,
  550758813625, 550762427880, 550766041533, 550769653582, 550773265048,
  550776874877, 550780484219, 550784091782, 550787698914, 550791304320,
  550794909181, 550798512559, 550802115170, 550805716297, 550809316730,
  550812915686, 550816514014, 550820110678, 550823706976, 550827301367,
  550830895375, 550834487807, 550838079509, 550841669803, 550845259366,
  550848847346, 550852434776, 550856020592, 550859605893, 550863189586,
  550866772703, 550870354152, 550873934945, 550877514321, 550881093045,
  550884670431, 550888246768, 550891821546, 550895396147, 550898968966,
  550902541246, 550906111971, 550909682053, 550913250528, 550916818481,
  550920384764, 550923950621, 550927514750, 550931078483, 550934640616,
  550938201981, 550941761883, 550945321145, 550948879038, 550952436149,
  550955991773, 550959546797, 550963100239, 550966653213, 550970204603,
  550973755239, 550977304429, 550980853016, 550984400123, 550987946673,
  550991491573, 550995035786, 550998578617, 551002120756, 551005661383,
  551009201381, 551012739889, 551016277845, 551019814192, 551023349946,
  551026884238, 551030417868, 551033949987, 551037481570, 551041011498,
  551044540981, 551048068826, 551051596106, 551055121870, 551058647015,
  551062170761, 551065693847, 551069215347, 551072736283, 551076255692,
  551079774433, 551083291766, 551086808435, 551090323631, 551093838333,
  551097351320, 551100863747, 551104374832, 551107885167, 551111394111,
  551114902386, 551118409082, 551121915338, 551125419988, 551128924077,
  551132426569, 551135928577, 551139429010, 551142928921, 551146427238,
  551149924849, 551153421286, 551156916835, 551160411043, 551163904636,
  551167396746, 551170888192, 551174378264, 551177867710, 551181355446,
  551184842875, 551188328772, 551191814022, 551195297608, 551198780845,
  551202262475, 551205743614, 551209223044, 551212702052, 551216179615,
  551219656543, 551223131892, 551226606804, 551230080012, 551233552794,
  551237024160, 551240494768, 551243964001, 551247432652, 551250899704,
  551254366412, 551257831458, 551261295920, 551264759047, 551268221464,
  551271682330, 551275142703, 551278601363, 551282059749, 551285516430,
  551288972736, 551292427480, 551295881688, 551299334373, 551302786536,
  551306237160, 551309687153, 551313135842, 551316583694, 551320030353,
  551323476262, 551326920689, 551330364604, 551333807037, 551337248932,
  551340689327, 551344129048, 551347567297, 551351005261, 551354441540,
  551357877339, 551361311433, 551364745238, 551368177451, 551371609096,
  551375039282, 551378468910, 551381897048, 551385324611, 551388750709,
  551392176305, 551395600356, 551399023944, 551402445946, 551405867392,
  551409287499, 551412706807, 551416124819, 551419542232, 551422958186,
  551426373530, 551429787458, 551433200963, 551436612823, 551440024072,
  551443434027, 551446843236, 551450251218, 551453658554, 551457064376,
  551460469695, 551463873445
]

def debitWord (i : Fin 327) : ℕ := candidates[i.val]?.getD 0

/-- This integer comparison uses the checked hard words. The candidate
marked debit still has to be proved to bound the actual marked mass. -/
theorem debit_room : ∀ i : Fin 327, debitWord i+18000001+36169708 ≤
    grossWord (baseWord (rowLo i)) (rowHi i) (rowHi i-472) := by decide +kernel

theorem debit_room_attained : debitWord (326:Fin 327)+18000001+36169708 =
    grossWord (baseWord (rowLo (326:Fin 327))) (rowHi (326:Fin 327)) (rowHi (326:Fin 327)-472) := by
  decide +kernel

theorem row_cover {n : ℕ} (rowValid : InFiniteScore 29504 30812 n) :
    ∃ i : Fin 327, InFiniteScore (rowLo i) (rowHi i) n := by
  obtain ⟨i,lower,upper⟩ := finite_score_grid_cover (rowSize:=4) (rows:=327) (by decide) rowValid
  exact ⟨i,lower,by simpa only [rowHi,rowLo,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using upper⟩

theorem band_of_debits {n : ℕ} (band : InFiniteScore 29504 30812 n)
    (debit : ∀ i : Fin 327, InFiniteScore (rowLo i) (rowHi i) n →
      ∀ A, A=n^2 ∨ A=n*(n+1) →
        (Grid.Q:ℝ)/«width» n*(∑ m∈halfSupport n A 5793,peakWeight n A m*
          marked (2*rowHi i:ℕ) (rowHi i-472:ℕ) m)/(rowHi i-472:ℕ) ≤ debitWord i) : HoldsAt n := by
  obtain ⟨i, rowValid⟩ := row_cover band
  have lower : 29504 ≤ rowLo i := by unfold rowLo; omega
  have order : rowLo i ≤ rowHi i := by unfold rowLo rowHi; omega
  have upper : rowHi i ≤ 30812 := by unfold rowHi; have := i.isLt; omega
  have room := debit_room i
  exact holdsAt_of_terminal_mark_with_square (squareCost:=18000001) lower order (by omega) rowValid
    (fun large => by simpa only [Nat.cast_ofNat] using square_loss_bridge large lower order upper rowValid)
    (debit i rowValid) (by omega)

/-- A readable terminal word supplies the physical local-fee bound. -/
theorem quote_of_readable_words_in_row {n A lo hi level p offset fee : ℕ} {initial : Bool}
    {P : Finset ℕ} {w : ℕ → ℝ} {table : TerminalWords}
    (lower : 29504 ≤ lo) (order : lo ≤ hi) (fit : lo ≤ 33536)
    (prime : p.Prime) (roughPrime : 5793 ≤ p) (last : (p:ℝ) < edge ((hi-472:ℕ):ℝ))
    (before : level ≤ smallScore p) (markedLevel : level ≤ 10400)
    (readable : feeAddress lo (smallScore p) offset ≤ terminalHigh)
    (marks : ∀ q∈P,q.Prime ∧ score q<(level:ℝ) ∧ score q-944≤w q)
    (state : table.Sound Grid.Q n A lo level initial ((5793:ℕ).primesBelow) P w)
    (quoted : roundedOffer table lo hi (smallScore p) offset ≤ fee) :
    (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 5793 (2*hi:ℕ) (hi-472:ℕ)/(hi-472:ℕ) ≤ fee := by
  have active := (BuchstabTwoCut.score_lt_edge prime).mpr last
  have pEdge : edge level ≤ (p:ℝ) :=
    le_of_not_gt (mt (BuchstabTwoCut.score_lt_edge prime).mpr (not_lt_of_ge before))
  have rebate : ((2*hi:ℕ):ℝ)-2*(↑(hi-472):ℝ) = 944 := by
    rw [Nat.cast_sub (by omega : 472≤hi)]
    push_cast
    ring
  have rough : (944:ℝ) ≤ score 5793 := by
    have bound := Greaves.score_mono (x:=(2:ℝ)^8) (by positivity) (by norm_num : (2:ℝ)^8≤5793)
    rw [HalfGreaves.score_pow_two] at bound
    norm_num at bound
    exact (by norm_num : (944:ℝ)≤1024).trans bound
  have members (q : ℕ) (member : q∈P) :
      q.Prime ∧ q<p ∧ score q<level ∧ score q-(((2*hi:ℕ):ℝ)-2*(↑(hi-472):ℝ)) ≤ w q := by
    obtain ⟨isPrime,small,weight⟩ := marks q member
    have earlier : (q:ℝ)<edge level := (lt_edge isPrime _).mp small
    rw [rebate]
    exact ⟨isPrime,by exact_mod_cast earlier.trans_le pEdge,small,weight⟩
  apply le_trans (b:=(roundedOffer table lo hi (smallScore p) offset:ℝ))
  · apply fee_of_terminal_words (z:=5793) (s:=feeAddress lo (smallScore p) offset)
      (by decide) (by omega) prime roughPrime last before (by unfold feeAddress; omega)
      readable (by omega) (by rw [rebate]; exact rough) members state
    exact readCharge_rounded (by omega) fit (by omega) (smallScore p) offset
  · exact_mod_cast quoted

theorem quote_of_readable_words {n A lo hi level p offset fee : ℕ} {initial : Bool}
    {P : Finset ℕ} {w : ℕ → ℝ} {table : TerminalWords}
    (lower : 29504 ≤ lo) (fixedWidth : hi=lo+4) (fit : lo ≤ 33536)
    (prime : p.Prime) (roughPrime : 5793 ≤ p) (last : (p:ℝ) < edge ((hi-472:ℕ):ℝ))
    (before : level ≤ smallScore p) (markedLevel : level ≤ 10400)
    (readable : feeAddress lo (smallScore p) offset ≤ terminalHigh)
    (marks : ∀ q∈P,q.Prime ∧ score q<(level:ℝ) ∧ score q-944≤w q)
    (state : table.Sound Grid.Q n A lo level initial ((5793:ℕ).primesBelow) P w)
    (quoted : roundedOffer table lo hi (smallScore p) offset ≤ fee) :
    (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 5793 (2*hi:ℕ) (hi-472:ℕ)/(hi-472:ℕ) ≤ fee :=
  quote_of_readable_words_in_row lower (by omega) fit prime roughPrime last before markedLevel
    readable marks state quoted

/-- A packed read supplies the word at the corresponding even address. -/
theorem quote_of_packed_read {n A lo hi level p offset fee cap : ℕ} {initial : Bool}
    {P : Finset ℕ} {w : ℕ → ℝ} {baseWords : Table} {saved : TerminalWords}
    (lower : 29504 ≤ lo) (fixedWidth : hi=lo+4) (upper : hi ≤ 30812)
    (prime : p.Prime) (roughPrime : 5793 ≤ p) (last : (p:ℝ) < edge ((hi-472:ℕ):ℝ))
    (before : level ≤ smallScore p) (markedLevel : level ≤ 10400) (nearby : offset ≤ 1)
    (even : 2∣feeAddress lo (smallScore p) offset)
    (marks : ∀ q∈P,q.Prime ∧ score q<(level:ℝ) ∧ score q-944≤w q)
    (state : (latticeFill baseWords saved 2 cap).Sound Grid.Q n A lo level initial
      ((5793:ℕ).primesBelow) P w)
    (quoted : roundedOffer saved lo hi (smallScore p) offset ≤ fee) :
    (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 5793 (2*hi:ℕ) (hi-472:ℕ)/(hi-472:ℕ) ≤ fee := by
  have readable : feeAddress lo (smallScore p) offset ≤ terminalHigh := by
    have active := (BuchstabTwoCut.score_lt_edge prime).mpr last
    unfold feeAddress terminalHigh
    omega
  have literal : roundedOffer (latticeFill baseWords saved 2 cap) lo hi (smallScore p) offset ≤ fee := by
    simpa only [roundedOffer,wordOffer,latticeFill,ite_eq_left even] using quoted
  exact quote_of_readable_words lower fixedWidth (by omega) prime roughPrime last before markedLevel
    readable marks state literal

/-- The remaining numerical input bounds the price-word sum. The remaining
physical input supplies those prices for the primes on each of the two sides. -/
theorem band_of_bank_quotes
    {n : ℕ} (band : InFiniteScore 29504 30812 n) (fees : Fin 327 → ℕ → ℕ)
    (budget : ∀ i, centeredMarkingWord (rowHi i-472) (fees i) ≤ debitWord i)
    (quotes : ∀ i : Fin 327, InFiniteScore (rowLo i) (rowHi i) n →
      ∀ A, A=n^2 ∨ A=n*(n+1) → ∀ p : ℕ, p.Prime → 5793≤p → (p:ℝ)<edge ((rowHi i-472:ℕ):ℝ) →
        (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 5793 (2*rowHi i:ℕ) (rowHi i-472:ℕ)/
          (rowHi i-472:ℕ) ≤ fees i (smallScore p)) : HoldsAt n := by
  apply band_of_debits band
  intro i rowValid A side
  have room : 3200 ≤ rowHi i-472 := by unfold rowHi; omega
  have markedBound := marked_readout_of_fee_total (fees i) (centered_bank_fee_total room (fees i)) (fun m hm =>
    (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1) (quotes i rowValid A side)
  exact markedBound.trans (by exact_mod_cast budget i)

/-- A directed prime-fee sum applies to any readable row within the sharp square bound. -/
theorem holdsAt_of_row_prime_quotes {n lo hi budget : ℕ} (fees : ℕ → ℕ)
    (lower : 30812 ≤ lo) (order : lo ≤ hi) (upper : hi ≤ 31296)
    (inRow : InFiniteScore lo hi n)
    (ledger : (∑ p ∈ (Nat.primesBelow ⌈edge ((hi-472:ℕ):ℝ)⌉₊).filter (fun p=>5793≤p),
      (fees (smallScore p):ℝ)/p) ≤ budget)
    (margin : budget+17200001 < grossWord (baseWord lo) hi (hi-472))
    (quotes : ∀ A, A=n^2 ∨ A=n*(n+1) → ∀ p : ℕ, p.Prime → 5793≤p →
      (p:ℝ)<edge ((hi-472:ℕ):ℝ) →
      (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 5793 (2*hi:ℕ) (hi-472:ℕ)/(hi-472:ℕ) ≤
        fees (smallScore p)) : HoldsAt n := by
  apply holdsAt_of_terminal_mark_with_square_at (by omega) order (by omega) inRow _ _ margin
  · intro large
    simpa only [Nat.cast_ofNat] using square_loss_sharp_through31296 large lower order upper inRow
  · intro A side
    exact marked_readout_of_fee_total fees ledger (fun m hm =>
      (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1) (quotes A side)

theorem holdsAt_of_centered_row_quotes {n lo hi budget : ℕ} (fees : ℕ → ℕ)
    (lower : 30812 ≤ lo) (order : lo ≤ hi) (upper : hi ≤ 31296)
    (inRow : InFiniteScore lo hi n)
    (ledger : centeredMarkingWord (hi-472) fees ≤ budget)
    (margin : budget+17200001 < grossWord (baseWord lo) hi (hi-472))
    (quotes : ∀ A, A=n^2 ∨ A=n*(n+1) → ∀ p : ℕ, p.Prime → 5793≤p →
      (p:ℝ)<edge ((hi-472:ℕ):ℝ) →
      (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 5793 (2*hi:ℕ) (hi-472:ℕ)/(hi-472:ℕ) ≤
        fees (smallScore p)) : HoldsAt n :=
  holdsAt_of_row_prime_quotes fees lower order upper inRow
    ((centered_bank_fee_total (by omega) fees).trans (by exact_mod_cast ledger)) margin quotes

def request (i : Fin 327) (k fee : ℕ) : ReadRequest :=
  ⟨rowLo i,rowHi i,k,(33536-rowLo i+(k+1))%2,fee⟩

/-- Complete routing, physical state validity, and the integer ledgers suffice
for both halves throughout the bridge. The state sequence is shared by all rows. -/
theorem band_of_accepted_reads
    {n : ℕ} (band : InFiniteScore 29504 30812 n) (fees : Fin 327 → ℕ → ℕ)
    {saved : ℕ → TerminalWords} {baseWords : Table} {level : ℕ → ℕ} {initial : ℕ → Bool}
    {P : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} {required : List ReadDemand}
    (budget : ∀ i, centeredMarkingWord (rowHi i-472) (fees i) ≤ debitWord i)
    (bounded : ∀ j, level j ≤ 10400)
    (marks : ∀ j, ∀ q∈P j, q.Prime ∧ score q<(level j:ℝ) ∧ score q-944≤w j q)
    (states : ∀ i : Fin 327, InFiniteScore (rowLo i) (rowHi i) n →
      ∀ A, A=n^2 ∨ A=n*(n+1) → ∀ j,
        (latticeFill baseWords (saved j) 2 (level j-944)).Sound
          Grid.Q n A (rowLo i) (level j) (initial j) ((5793:ℕ).primesBelow) (P j) (w j))
    (catalogue : ∀ (i : Fin 327) (k : ℕ), 1600≤k → k<rowHi i-472 →
      ∃ j, ReadDemand.mk j (request i k (fees i k)) ∈ required ∧ level j ≤ k)
    (accepted : ∀ demand∈required, roundedOffer (saved demand.stage)
      demand.query.lo demand.query.hi demand.query.score demand.query.offset ≤ demand.query.fee) :
    HoldsAt n := by
  apply band_of_bank_quotes band fees budget
  intro i rowValid A side p prime rough last
  have active : p∈MarkBuckets.bucket 1600 (rowHi i-472) := by
    rw [←physical_bucket]
    exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr last,prime⟩,rough⟩
  obtain ⟨_,lower,upper⟩ := score_members.mp active
  obtain ⟨j,member,earlier⟩ := catalogue i (smallScore p) lower upper
  have bound := accepted _ member
  change roundedOffer (saved j) (rowLo i) (rowHi i) (smallScore p)
    (request i (smallScore p) (fees i (smallScore p))).offset ≤ fees i (smallScore p) at bound
  have first : 29504≤rowLo i := by unfold rowLo; omega
  have fixed : rowHi i=rowLo i+4 := by unfold rowHi rowLo; omega
  have lastRow : rowHi i≤30812 := by unfold rowHi; have := i.isLt; omega
  have nearby : (request i (smallScore p) (fees i (smallScore p))).offset≤1 := by
    change (33536-rowLo i+(smallScore p+1))%2≤1
    omega
  have even : 2∣feeAddress (rowLo i) (smallScore p)
      (request i (smallScore p) (fees i (smallScore p))).offset := by
    change 2∣33536-rowLo i+(smallScore p+1)+(33536-rowLo i+(smallScore p+1))%2
    omega
  exact quote_of_packed_read first fixed lastRow prime rough last earlier (bounded j) nearby even
    (marks j) (states i rowValid A side j) bound

#print axioms debit_room
#print axioms debit_room_attained
#print axioms band_of_debits
#print axioms quote_of_packed_read
#print axioms quote_of_readable_words_in_row
#print axioms band_of_bank_quotes
#print axioms holdsAt_of_centered_row_quotes
#print axioms holdsAt_of_row_prime_quotes
#print axioms band_of_accepted_reads

end OppermannP2.HalfTerminalQuadratic.Gap

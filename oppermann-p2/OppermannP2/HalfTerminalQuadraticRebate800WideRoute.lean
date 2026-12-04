import OppermannP2.HalfTerminalQuadraticRebate800WideRows
import OppermannP2.HalfTerminalQuadraticRebate800EndpointAffine
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryTwoRoutes
import OppermannP2.HalfTerminalQuadraticRebate800Active

/-! Read geometry for reusing recorded physical endpoints on wider rows. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows

open Rebate800Schedule (count State level level_bound recordedStage recordedStage_le)
open Rebate800RightEndpoints (Endpoint)
open Rebate800Routes (Run)
open Rebate800Initial (HardAgrees ordinaryReplay ordinary_active)
open LegendreP2.FiniteSieve
open private closed from OppermannP2.HalfTerminalQuadraticRebate800OrdinaryTwoRoutes

/-- All candidate offsets still fit on score intervals as wide as 399. -/
theorem address_fits {lo hi k offset : ℕ}
    (span : hi ≤ lo+399) (before : k < hi-400) (off : offset ≤ 512) (fit : lo ≤ 33536) :
    feeAddress lo k offset ≤ terminalHigh := by
  unfold feeAddress terminalHigh
  omega

/-- The recorded hard and marked bounds at one endpoint can quote any new
row reaching that address. The translation only changes the coefficient
of the hard word. -/
theorem read_at_endpoint {n A lo hi slot k fee : ℕ} {words : TerminalWords} {point : Endpoint}
    (slotFits : slot ≤ count) (levelFits : level (recordedStage slot) ≤ k)
    (physical : State n A lo slot words) (ordered : feeAddress lo k 0 ≤ point.address)
    (fits : point.address ≤ terminalHigh) (dominated : point.Dominates words)
    (receipt : point.mark+((hi-lo+(point.address-feeAddress lo k 0):ℕ):ℤ)*point.hard
      ≤ ((hi-400)*fee:ℕ)) :
    ∃ stage offset table, stage ≤ count ∧ level (recordedStage stage) ≤ k ∧
      feeAddress lo k offset ≤ terminalHigh ∧ State n A lo stage table ∧
      rawOffer table (feeAddress lo k offset) (hi-lo+offset) ≤ ((hi-400)*fee:ℕ) := by
  let offset := point.address-feeAddress lo k 0
  have atAddress : feeAddress lo k offset=point.address := by
    unfold offset feeAddress at *
    omega
  refine ⟨slot,offset,words,slotFits,levelFits,atAddress ▸ fits,physical,?_⟩
  rw [atAddress]
  unfold rawOffer
  exact (add_le_add dominated.2
    (mul_le_mul_of_nonneg_left dominated.1 (Int.natCast_nonneg _))).trans receipt

/-- Changing only the lower endpoint and decreasing the offset by the same
difference preserves the absolute address, the span and the quoted cap. -/
theorem same_top_quote {lo start hi k offset fee : ℕ} {words : TerminalWords}
    (geometry : lo ≤ start ∧ start ≤ hi ∧ start ≤ 33536)
    (enough : start-lo ≤ offset)
    (receipt : rawOffer words (feeAddress start k offset) (hi-start+offset) ≤ ((hi-400)*fee:ℕ)) :
    rawOffer words (feeAddress lo k (offset-(start-lo))) (hi-lo+(offset-(start-lo))) ≤ ((hi-400)*fee:ℕ) := by
  obtain ⟨left,order,fit⟩ := geometry
  have address : feeAddress lo k (offset-(start-lo)) = feeAddress start k offset := by
    unfold feeAddress
    omega
  have span : hi-lo+(offset-(start-lo))=hi-start+offset := by omega
  rwa [address,span]

/-- A bound read at an old span needs just the extra copies of the same hard
word to serve a longer span. -/
theorem extended_offer {span newSpan address : ℕ} {words : TerminalWords} {oldCap hardCap : ℤ}
    (order : span ≤ newSpan) (old : rawOffer words address span ≤ oldCap)
    (hard : words.hard.pos address ≤ hardCap) :
    rawOffer words address newSpan ≤ oldCap+((newSpan-span:ℕ):ℤ)*hardCap := by
  have translated := rawOffer_add_span words address span (newSpan-span)
  rw [show span+(newSpan-span)=newSpan by omega] at translated
  rw [translated]
  exact add_le_add old (mul_le_mul_of_nonneg_left hard (Int.natCast_nonneg _))

/-- The two archived caps cover intermediate widths without a new hard word. -/
theorem interpolated_offer {spanWidth offset address : ℕ} {words : TerminalWords} {unit wide : ℤ}
    (low : 1 ≤ spanWidth) (high : spanWidth ≤ 4)
    (narrow : rawOffer words address (1+offset) ≤ unit)
    (broad : rawOffer words address (4+offset) ≤ wide) :
    3*rawOffer words address (spanWidth+offset) ≤
      ((4-spanWidth:ℕ):ℤ)*unit+((spanWidth-1:ℕ):ℤ)*wide := by
  have identity : 3*rawOffer words address (spanWidth+offset) =
      ((4-spanWidth:ℕ):ℤ)*rawOffer words address (1+offset)+
        ((spanWidth-1:ℕ):ℤ)*rawOffer words address (4+offset) := by
    unfold rawOffer
    push_cast [Nat.cast_sub low, Nat.cast_sub high]
    ring
  rw [identity]
  exact add_le_add (mul_le_mul_of_nonneg_left narrow (Int.natCast_nonneg _))
    (mul_le_mul_of_nonneg_left broad (Int.natCast_nonneg _))

private theorem ordinaryHard_pos_le (Q top : ℕ) (g : Group) (table : Table) (address : ℕ) :
    (Rebate.ordinaryHard Q top g table).pos address ≤ table.pos address := by
  have scanBound (length : ℕ) : (scan Q g table true address length).2 ≤ table.pos address := by
    induction length with
    | zero => exact le_rfl
    | succ j ih =>
      rw [scan]
      split
      · exact (min_le_left ..).trans ih
      · exact ih
  unfold Rebate.ordinaryHard best
  split
  · rfl
  · exact scanBound _

/-- An earlier replay checkpoint can bound the hard slope at a later route.
The ordinary positive hard sieve includes the empty truncation at each step. -/
theorem ordinaryReplay_hard_antitone (address : ℕ) :
    Antitone (fun slot => (ordinaryReplay (recordedStage slot)).hard.pos address) := by
  apply antitone_nat_of_succ_le
  intro slot
  by_cases present : Rebate800Schedule.active (slot+1)
  · rw [show recordedStage (slot+1)=slot+1 by
          unfold recordedStage
          exact Nat.findGreatest_eq present, ordinaryReplay.eq_2]
    exact ordinaryHard_pos_le ..
  · rw [show recordedStage (slot+1)=recordedStage slot by
          unfold recordedStage
          exact Nat.findGreatest_of_not present]

/-- Verified packed hard words can use the same earlier checkpoint bound. -/
theorem packedHard_le_checkpoint {first last address : ℕ} {before laterWords : Packed.Pair}
    (order : first ≤ last) (live : address ≤ terminalHigh)
    (earlier : HardAgrees first before) (later : HardAgrees last laterWords) :
    (Simd.wordTable Simd.words laterWords).pos address ≤ (Simd.wordTable Simd.words before).pos address := by
  calc
    _ = (ordinaryReplay last).hard.pos address := (later address live).1.symm
    _ ≤ (ordinaryReplay first).hard.pos address := by
      simpa only [recordedStage, Nat.findGreatest_eq (ordinary_active _)] using
        ordinaryReplay_hard_antitone address order
    _ = _ := (earlier address live).1

/-- Reuse the verified route for an absolute address, without referring to
the old 544-row grid. -/
theorem locate_tail {lo hi k : ℕ} (upper : hi ≤ 31296) (tail : 8193 ≤ k)
    (address : feeAddress lo k 0 < 33141) (order : lo < hi) :
    ∃ run ∈ Rebate800OrdinaryTwoRoutes.runs,
      run.bounds.lower ≤ feeAddress lo k 0-10435 ∧
      feeAddress lo k 0-10435 < run.bounds.upper ∧ run.bounds.stage ≤ count ∧
      level (recordedStage run.bounds.stage) ≤ k ∧ run.offset ≤ 512 ∧
      feeAddress lo k run.offset = 10435+(feeAddress lo k 0-10435)+run.offset := by
  have start : 10435 ≤ feeAddress lo k 0 := by unfold feeAddress; omega
  have stop : feeAddress lo k 0-10435 < 22706 := by omega
  obtain ⟨bounds,present,first,last,_⟩ :=
    CompressedTail.locate_run_through closed (Nat.zero_le _) stop
  obtain ⟨run,used,rfl⟩ := List.mem_map.mp present
  obtain ⟨stage,off⟩ := Rebate800OrdinaryTwoRoutes.parameters used
  refine ⟨run,used,first,last,stage,(level_bound ((recordedStage_le _).trans stage)).trans tail,off,?_⟩
  unfold feeAddress at *
  omega

theorem tail_extension {lo hi k : ℕ} (span : hi ≤ lo+48) (before : k < hi-400)
    (fit : lo ≤ 33536) (previous : 33141 ≤ feeAddress lo k 0) :
    33141 ≤ feeAddress lo k 0 ∧ feeAddress lo k 0 < 33185 := by
  refine ⟨previous,?_⟩
  unfold feeAddress
  omega

#print axioms read_at_endpoint
#print axioms extended_offer
#print axioms interpolated_offer
#print axioms ordinaryReplay_hard_antitone
#print axioms packedHard_le_checkpoint
#print axioms locate_tail

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows

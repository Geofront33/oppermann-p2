import OppermannP2.HalfTerminalQuadraticRebate800EndpointAffine
import OppermannP2.HalfTerminalQuadraticRebate800SmallGuard
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryTwoRoutes

/-! A uniform fee allowance lets the original fee tape serve another certified physical replay. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData

open Rebate800Budget (rowLo rowHi trimAt square)
open Rebate800Schedule (count level recordedStage State headSlot headSlot_in headSlot_recorded_score)
open Rebate800Routes (index)
open LegendreP2.Elementary (up)
open private le_up_mul from LegendreP2.Elementary
open private wide unit wide_count unit_count from OppermannP2.HalfTerminalQuadraticRebate800FeeBounds
open private initial_index index_add from OppermannP2.HalfTerminalQuadraticRebate800FeeRoutes

set_option Elab.async false
set_option maxRecDepth 60000

def GuardedReadsAt (guard n : ℕ) : Prop :=
  ∀ i, InFiniteScore (rowLo i) (rowHi i) n → ∀ A, A=n^2 ∨ A=n*(n+1) →
    ∀ k, 1600 ≤ k → k < trimAt i →
      ∃ slot offset words, slot ≤ count ∧ level (recordedStage slot) ≤ k ∧ offset ≤ 512 ∧
        State n A (rowLo i) slot words ∧
        rawOffer words (feeAddress (rowLo i) k offset) (rowHi i-rowLo i+offset) ≤
          trimAt i*(fees i k+guard)

theorem guardedReadsAt_667 (n : ℕ) : GuardedReadsAt 667 n ↔ GuardedReads n := Iff.rfl

theorem holdsAt_of_guarded_reads_at {guard n : ℕ} (band : InFiniteScore 29504 31296 n)
    (buffer : guard*3 < 667*243+1218699) (reads : GuardedReadsAt guard n) : HoldsAt n := by
  apply Rebate800SharedReads.holdsAt_of_fee_room_three band fees charge centered_le_charge ?_ reads
  intro i
  exact (show charge i+guard*3+square i < charge i+667*243+square i+1218699 by omega).trans_le
    (margin_room i)

theorem holdsAt_of_buffered_reads {n : ℕ} (band : InFiniteScore 29504 31296 n)
    (reads : GuardedReadsAt 25000 n) : HoldsAt n :=
  holdsAt_of_guarded_reads_at band (by decide) reads

def GuardedHeadCapsAt (guard : ℕ) (saved : ℕ → TerminalWords) : Prop :=
  ∀ (i : Fin 544) k, 1600≤k → k<8193 → k<trimAt i →
    rawOffer (saved (recordedStage (headSlot k))) (feeAddress (rowLo i) k 0) (rowHi i-rowLo i) ≤
      trimAt i*(fees i k+guard)

/-- The two spans share one absolute address and state. The raw allowance is independent of the row. -/
def OrdinaryTwoTailCaps (guard : ℕ) (saved : ℕ → TerminalWords) : Prop :=
  ∀ run ∈ Rebate800OrdinaryTwoRoutes.runs, ∀ j, run.bounds.lower≤j → j<run.bounds.upper →
    (131≤j → j<22706 →
      rawOffer (saved (recordedStage run.bounds.stage)) (10435+j+run.offset) (4+run.offset) ≤
        Wide.raw (j-131)+29108*guard) ∧
    (j<22703 →
      rawOffer (saved (recordedStage run.bounds.stage)) (10435+j+run.offset) (1+run.offset) ≤
        Unit.raw j+29108*guard)

theorem row_tail_quote_of_bounds {guard : ℕ} {words : TerminalWords} {i : Fin 544} {k offset : ℕ}
    (late : 8193≤k) (inside : k<trimAt i)
    (rawBound :
      (131 ≤ index i k → index i k<22706 →
        rawOffer words (10435+index i k+offset) (4+offset) ≤ Wide.raw (index i k-131)+29108*guard) ∧
      (index i k<22703 →
        rawOffer words (10435+index i k+offset) (1+offset) ≤ Unit.raw (index i k)+29108*guard)) :
    rawOffer words (10435+index i k+offset) (rowHi i-rowLo i+offset) ≤ trimAt i*(fees i k+guard) := by
  let j := index i k
  have rawSmall :
      rawOffer words (10435+j+offset)
        (rowHi i-rowLo i+offset) ≤ tailRaw i (k-8193)+29108*guard := by
    have atStart := initial_index i
    have move := index_add i late
    have fits := Nat.sub_lt_sub_right late inside
    by_cases h : i.val<416
    · rw [dite_eq_left h] at atStart
      have addr : j=131+4*(wide i h).val+(k-8193) :=
        move.trans (congrArg (·+(k-8193)) atStart)
      rw [wide_count i h] at fits
      have span : rowHi i-rowLo i=4 := by simp [rowHi,h]
      rw [span,tailRaw,dite_eq_left h,←(show j-131=4*(wide i h).val+(k-8193) by omega)]
      exact rawBound.1 (by omega) (by omega)
    · rw [dite_eq_right h] at atStart
      have addr : j=(unit i h).val+(k-8193) := move.trans (congrArg (·+(k-8193)) atStart)
      rw [unit_count i h] at fits
      have span : rowHi i-rowLo i=1 := by simp [rowHi,h]
      rw [span,tailRaw,dite_eq_right h,←addr]
      exact rawBound.2 (by omega)
  have lower := (Rebate800SharedReads.guard_row_bounds i).1
  have positive : 0<trimAt i := by omega
  have room : tailRaw i (k-8193)+29108*guard ≤ trimAt i*(fees i k+guard) := by
    rw [fees,ite_eq_right (not_lt_of_ge late),Nat.mul_add,Nat.mul_comm (trimAt i) (up _ _)]
    exact Nat.add_le_add (le_up_mul _ _ positive) (Nat.mul_le_mul_right _ lower)
  exact rawSmall.trans (by exact_mod_cast room)


private theorem row_tail_quote {guard : ℕ} {saved : ℕ → TerminalWords} {i : Fin 544} {k : ℕ}
    (caps : OrdinaryTwoTailCaps guard saved) (late : 8193≤k) (inside : k<trimAt i)
    {run : Rebate800Routes.Run} (used : run∈Rebate800OrdinaryTwoRoutes.runs)
    (low : run.bounds.lower ≤ index i k) (high : index i k < run.bounds.upper) :
    rawOffer (saved (recordedStage run.bounds.stage)) (10435+index i k+run.offset)
        (rowHi i-rowLo i+run.offset) ≤ trimAt i*(fees i k+guard) :=
  row_tail_quote_of_bounds late inside (caps run used _ low high)

theorem buffered_reads_of_ordinary_two_caps {guard : ℕ} {saved : ℕ → TerminalWords}
    (states : ValidStates saved) (head : GuardedHeadCapsAt guard saved)
    (tail : OrdinaryTwoTailCaps guard saved) (n : ℕ) : GuardedReadsAt guard n := by
  intro i band A side k first inside
  by_cases early : k<8193
  · refine ⟨headSlot k,0,saved (recordedStage (headSlot k)),headSlot_in k,headSlot_recorded_score k,
      by decide,states n i band A side (headSlot k) (headSlot_in k),?_⟩
    simpa only [Nat.add_zero] using head i k first early inside
  · have late := Nat.le_of_not_gt early
    obtain ⟨run,used,low,high,slot,score,offset⟩ := Rebate800OrdinaryTwoRoutes.locate late inside
    refine ⟨run.bounds.stage,run.offset,saved (recordedStage run.bounds.stage),slot,score,offset,
      states n i band A side run.bounds.stage slot,?_⟩
    rw [←(Rebate800Routes.geometry (offset:=run.offset) late inside).2]
    exact row_tail_quote tail late inside used low high

theorem buffered_reads_of_ordinary_two_upper_bands {guard : ℕ} {saved : ℕ → TerminalWords}
    (states : ValidStates saved) (head : Rebate800RightEndpoints.HeadUpperBandsAt guard saved)
    (tail : OrdinaryTwoTailCaps guard saved) (n : ℕ) : GuardedReadsAt guard n := by
  intro i band A side k first inside
  by_cases early : k<8193
  · obtain ⟨segment, lo, hi, checked, agrees⟩ := head i k first early inside
    exact Rebate800RightEndpoints.EndpointBand.read_of_upper (band:=segment) (guard:=guard) early lo hi (headSlot_in k) (headSlot_recorded_score k)
      (states n i band A side (headSlot k) (headSlot_in k)) agrees checked
  · have late := Nat.le_of_not_gt early
    obtain ⟨run,used,low,high,slot,score,offset⟩ := Rebate800OrdinaryTwoRoutes.locate late inside
    refine ⟨run.bounds.stage,run.offset,saved (recordedStage run.bounds.stage),slot,score,offset,
      states n i band A side run.bounds.stage slot,?_⟩
    rw [←(Rebate800Routes.geometry (offset:=run.offset) late inside).2]
    exact row_tail_quote tail late inside used low high

theorem buffered_reads_of_ordinary_two_bands {guard : ℕ} {saved : ℕ → TerminalWords}
    (states : ValidStates saved) (head : Rebate800RightEndpoints.HeadBandsAt guard saved)
    (tail : OrdinaryTwoTailCaps guard saved) (n : ℕ) : GuardedReadsAt guard n :=
  buffered_reads_of_ordinary_two_upper_bands states head.upper tail n

#print axioms buffered_reads_of_ordinary_two_upper_bands
#print axioms holdsAt_of_buffered_reads
#print axioms buffered_reads_of_ordinary_two_caps

end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData

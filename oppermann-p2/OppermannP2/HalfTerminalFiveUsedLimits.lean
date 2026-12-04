import OppermannP2.HalfTerminalFiveRowReplay
import OppermannP2.HalfTerminalFiveObservedBlock
import OppermannP2.HalfTerminalFiveFeeWords
import OppermannP2.HalfTerminalFiveWitnessMap

/-! A row needs observations only through the highest stage used by its quotes. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2 FiniteSieve
open private cutoff_score from OppermannP2.HalfTerminalFiveRowReplay

set_option Elab.async false
set_option maxRecDepth 14000

private instance (lo hi k : ℕ) (fee stage : ℕ → ℕ) (limits : ℕ → Limits) :
    Decidable (rowClaim lo hi k fee stage limits) := by
  unfold rowClaim
  infer_instance

def checkRowThrough (lo hi last : ℕ) (fee stage : ℕ → ℕ) (limits : ℕ → Limits) : Bool :=
  (List.range' 1664 (hi-416-1664)).all fun k =>
    decide (stage k ≤ last ∧ rowClaim lo hi k fee stage limits)

theorem rowClaim_of_checkThrough {lo hi last k : ℕ} {fee stage : ℕ → ℕ}
    {limits : ℕ → Limits} (active : 1664 ≤ k) (below : k<hi-416)
    (checked : checkRowThrough lo hi last fee stage limits=true) :
    stage k ≤ last ∧ rowClaim lo hi k fee stage limits := by
  apply of_decide_eq_true (List.all_eq_true.mp checked k ?_)
  exact List.mem_range'_1.mpr ⟨active,by omega⟩

theorem checkRowThrough_of_checkRow {lo hi last : ℕ} {fee stage : ℕ → ℕ}
    {limits : ℕ → Limits} (checked : checkRow lo hi fee stage limits=true)
    (bounded : ∀ k, 1664≤k → k<hi-416 → stage k≤last) :
    checkRowThrough lo hi last fee stage limits=true := by
  apply List.all_eq_true.mpr
  intro k member
  obtain ⟨low,high⟩ := List.mem_range'_1.mp member
  have before : k<hi-416 := by omega
  exact decide_eq_true ⟨bounded k low before,rowClaim_of_check low before checked⟩

theorem holdsAt_of_checked_row_through_of_positive {n i last marks : ℕ} (live : i<442)
    (band : InFiniteScore (rowLeft i) (rowRight i) n)
    (fee stage : ℕ → ℕ) (limits : ℕ → Limits)
    (checked : checkRowThrough (rowLeft i) (rowRight i) last fee stage limits=true)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A (rowLeft i) limits 0 (last+1))
    (debit : centeredDebit (rowRight i-416) fee ≤ marks)
    (positive : marks+squareWord (rowRight i-416) <
      HalfJoint.grossWord (baseWord (rowLeft i)) (rowRight i) (rowRight i-416)) : HoldsAt n := by
  obtain ⟨lower,order,upper,span⟩ := row_shape live
  apply holdsAt_of_centered_quotes lower order upper band fee
  · intro A side p prime cut top
    let k := smallScore p
    have early := (BuchstabTwoCut.score_lt_edge prime).mpr top
    have ⟨used,_,eligible,room,claim⟩ := rowClaim_of_checkThrough (cutoff_score prime cut) early checked
    obtain ⟨pack,physical,word⟩ := observed A side (stage k) (Nat.zero_le _) (Nat.lt_succ_of_le used)
    exact actual_quote_of_observed lower order upper span prime cut top eligible room physical word claim
  · exact (Nat.add_le_add_right debit _).trans_lt positive

theorem holdsAt_of_checked_row_through {n i last : ℕ} (live : i<442)
    (band : InFiniteScore (rowLeft i) (rowRight i) n)
    (fee stage : ℕ → ℕ) (limits : ℕ → Limits)
    (checked : checkRowThrough (rowLeft i) (rowRight i) last fee stage limits=true)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A (rowLeft i) limits 0 (last+1))
    (debit : centeredDebit (rowRight i-416) fee ≤ centeredRowCost i) : HoldsAt n := by
  apply holdsAt_of_checked_row_through_of_positive live band fee stage limits checked observed debit
  have positive := centered_row_margin live
  omega

theorem holdsAt_of_checked_rows_through {n last : ℕ} (band : InFiniteScore 25984 29504 n)
    (limits : ℕ → Limits) (fee stage : ℕ → ℕ → ℕ)
    (checked : ∀ i, i<442 → checkRowThrough (rowLeft i) (rowRight i) last (fee i) (stage i) limits=true)
    (observed : ∀ i, i<442 → InFiniteScore (rowLeft i) (rowRight i) n →
      ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A (rowLeft i) limits 0 (last+1))
    (debit : ∀ i, i<442 → centeredDebit (rowRight i-416) (fee i) ≤ centeredRowCost i) : HoldsAt n := by
  obtain ⟨i,live,inside⟩ := row_cover band
  exact holdsAt_of_checked_row_through live inside (fee i) (stage i) limits (checked i live)
    (observed i live inside) (debit i live)

theorem witness_word_count (i : ℕ) : WitnessMap.wordCount i = rowRight i-416-1664 := by
  unfold WitnessMap.wordCount rowRight rowLeft
  split_ifs <;> omega

theorem FeeWords.stage_bound_of_slice {words : FeeWords} {i k : ℕ}
    (same : words.stages=WitnessMap.slice i) (listed : i<442)
    (active : 1664≤k) (below : k<rowRight i-416) : words.stage k≤WitnessMap.horizon := by
  change StageCap.digit words.stages (k-1664)≤WitnessMap.horizon
  rw [same]
  apply WitnessMap.selected_stage_bound listed
  rw [witness_word_count]
  omega

#print axioms rowClaim_of_checkThrough
#print axioms checkRowThrough_of_checkRow
#print axioms holdsAt_of_checked_row_through_of_positive
#print axioms holdsAt_of_checked_row_through
#print axioms holdsAt_of_checked_rows_through
#print axioms FeeWords.stage_bound_of_slice

end OppermannP2.HalfTerminalFive

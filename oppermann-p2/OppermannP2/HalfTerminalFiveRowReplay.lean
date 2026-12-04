import OppermannP2.HalfTerminalFiveObservation
import OppermannP2.HalfTerminalFiveCenteredCost
import OppermannP2.HalfTerminalFiveCenteredWords

/-! Join checked stage observations and centered row budgets. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Cutpoints (edge)

set_option maxRecDepth 13000

theorem row_shape {i : ℕ} (live : i<442) :
    25984 ≤ rowLeft i ∧ rowLeft i ≤ rowRight i ∧ rowRight i ≤ 29504 ∧
      (rowRight i-rowLeft i=4 ∨ rowRight i-rowLeft i=16) := by
  simp only [rowRight,rowLeft]
  split_ifs <;> omega

theorem row_adjacent (i : ℕ) : rowRight i=rowLeft (i+1) := by
  unfold rowRight rowLeft
  split_ifs <;> omega

theorem row_cover {n : ℕ} (band : InFiniteScore 25984 29504 n) :
    ∃ i, i<442 ∧ InFiniteScore (rowLeft i) (rowRight i) n := by
  have prefixBand (i : ℕ) (ceiling : (n+1)^128 ≤ 2^(rowRight i)) :
      ∃ j, j ≤ i ∧ InFiniteScore (rowLeft j) (rowRight j) n := by
    induction i with
    | zero => exact ⟨0,le_rfl,band.1,ceiling⟩
    | succ i ih =>
      by_cases previous : (n+1)^128 ≤ 2^(rowRight i)
      · obtain ⟨j,idx,found⟩ := ih previous
        exact ⟨j,idx.trans (Nat.le_succ _),found⟩
      · exact ⟨i+1,le_rfl,by rw [←row_adjacent]; exact (lt_of_not_ge previous).le,ceiling⟩
  obtain ⟨i,upper,body⟩ := prefixBand 441 band.2
  exact ⟨i,by omega,body⟩

def rowClaim (lo hi k : ℕ) (fee stage : ℕ → ℕ) (limits : ℕ → Limits) : Prop :=
  let i := stage k
  i ≤ 2708 ∧ stageLevel i ≤ k ∧ 2*stageLevel i+(hi-416)≤2*hi ∧
    (limits i).read (hi-lo) (referenceAddress lo k) ≤ ((fee k*(hi-416):ℕ):ℤ)

def checkRow (lo hi : ℕ) (fee stage : ℕ → ℕ) (limits : ℕ → Limits) : Bool :=
  (List.range' 1664 (hi-416-1664)).all fun k =>
    decide (stage k ≤ 2708 ∧ stageLevel (stage k) ≤ k ∧
      2*stageLevel (stage k)+(hi-416) ≤ 2*hi ∧
      (limits (stage k)).read (hi-lo) (referenceAddress lo k) ≤ ((fee k*(hi-416):ℕ):ℤ))

theorem rowClaim_of_check {lo hi k : ℕ} {fee stage : ℕ → ℕ} {limits : ℕ → Limits}
    (active : 1664 ≤ k) (below : k<hi-416) (checked : checkRow lo hi fee stage limits=true) :
    rowClaim lo hi k fee stage limits := by
  apply of_decide_eq_true (List.all_eq_true.mp checked k ?_)
  exact List.mem_range'_1.mpr ⟨active,by omega⟩

private theorem cutoff_score {p : ℕ} (prime : p.Prime) (cut : 8192 ≤ p) : 1664 ≤ smallScore p := by
  have boundary : edge (1664:ℝ)=8192 := by
    norm_num [edge,show (1664:ℝ)/128=(13:ℕ) by norm_num,Real.rpow_natCast]
  apply le_of_not_gt
  intro earlier
  have before := (BuchstabTwoCut.score_lt_edge prime).mp earlier
  norm_num only [Nat.cast_ofNat] at before
  rw [boundary] at before
  exact before.not_ge (by exact_mod_cast cut)

theorem holdsAt_of_packed_row {n i : ℕ} (rowLive : i<442)
    (band : InFiniteScore (rowLeft i) (rowRight i) n)
    (fee stage : ℕ → ℕ) (limits : ℕ → Limits)
    (rows : ∀ k, 1664 ≤ k → k<rowRight i-416 → rowClaim (rowLeft i) (rowRight i) k fee stage limits)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ∀ i', i'≤2708 →
      ∃ pack, (physicalPrefix i' pack).Sound n A (rowLeft i) ∧ (limits i').check pack=true)
    (debit : centeredDebit (rowRight i-416) fee ≤ centeredRowCost i) : HoldsAt n := by
  obtain ⟨lower,order,upper,span⟩ := row_shape rowLive
  apply holdsAt_of_centered_quotes lower order upper band fee
  · intro A side p prime cut top
    let k := smallScore p
    have early := (BuchstabTwoCut.score_lt_edge prime).mpr top
    obtain ⟨live,eligible,room,claim⟩ := rows k (cutoff_score prime cut) early
    obtain ⟨pack,physical,word⟩ := observed A side (stage k) live
    exact actual_quote_of_observed lower order upper span prime cut top eligible room physical word claim
  · have room := centered_row_margin rowLive
    omega

theorem holdsAt_of_checked_rows {n : ℕ}
    (band : InFiniteScore 25984 29504 n)
    (limits : ℕ → Limits) (fees stages : ℕ → ℕ → ℕ)
    (checked : ∀ i, i<442 →
      checkRow (rowLeft i) (rowRight i) (fees i) (stages i) limits=true)
    (observed : ∀ i, i<442 → InFiniteScore (rowLeft i) (rowRight i) n →
      ∀ A, A=n^2 ∨ A=n*(n+1) → ∀ j, j ≤ 2708 →
        ∃ pack, (physicalPrefix j pack).Sound n A (rowLeft i) ∧ (limits j).check pack=true)
    (debits : ∀ i, i<442 → centeredDebit (rowRight i-416) (fees i) ≤ centeredRowCost i) :
    HoldsAt n := by
  obtain ⟨i,live,rowBand⟩ := row_cover band
  exact holdsAt_of_packed_row live rowBand (fees i) (stages i) limits
    (fun _ lo hi => rowClaim_of_check lo hi (checked i live)) (observed i live rowBand) (debits i live)

#print axioms row_cover
#print axioms rowClaim_of_check
#print axioms holdsAt_of_packed_row
#print axioms holdsAt_of_checked_rows

end OppermannP2.HalfTerminalFive

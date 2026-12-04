import OppermannP2.HalfTerminalQuadraticStock64PrefixDecrease
import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipal

/-! Every archived quartet is priced by its first score. The same runs certify nonnegative prices. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open OrdinaryPackedRuns
open Rebate800RightEndpoints (Endpoint BandColumn)
open Rebate800WideRows (headColumn)
open LegendreP2.Joint.PrimeSegments (scoreAt)
open private Selection Selection.stop Selection.index select prefixRuns prefixFirst from
  OppermannP2.HalfTerminalQuadraticStock64Prefix
open private fastHeight height_bounds from OppermannP2.HalfTerminalQuadraticStock64PrefixDecrease

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0

def principalChoice : ℕ → ℕ := fun _ => 0

theorem principalChoice_valid (j : ℕ) (_ : j < 96) : principalChoice j < 4 := by
  change 0 < 4
  decide

private theorem checkedQuartetA : (List.range' 2816 192).all columnsDecrease = true :=
  lateStockEq% "Prefix quartet decreases 2816–3007"

private theorem checkedQuartetB : (List.range' 3008 192).all columnsDecrease = true :=
  lateStockEq% "Prefix quartet decreases 3008–3199"

theorem prefixNumerator_quartet_adjacent (i : Fin 99) {k : ℕ} (first : 2816 ≤ k) (last : k < 3200) :
    prefixNumerator (prefixPoint i (k+1)) (k+1) ((rowAt i).hi-400) ≤
      prefixNumerator (prefixPoint i k) k ((rowAt i).hi-400) := by
  have checked : columnsDecrease k = true := by
    by_cases early : k < 3008
    · exact List.all_eq_true.mp checkedQuartetA k (List.mem_range'_1.mpr ⟨first, by omega⟩)
    · exact List.all_eq_true.mp checkedQuartetB k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact prefixNumerator_decrease_of_check i checked

theorem principalChoice_domination (i : Fin 99) (j : ℕ) (used : j < 96) (t : ℕ) (within : t < 4) :
    prefixNumerator (prefixPoint i (scoreAt j+t)) (scoreAt j+t) ((rowAt i).hi-400) ≤
      prefixNumerator (prefixPoint i (scoreAt j+principalChoice j)) (scoreAt j+principalChoice j) ((rowAt i).hi-400) := by
  have step (a : ℕ) (small : a < 3) := prefixNumerator_quartet_adjacent i (k:=scoreAt j+a)
    (by unfold scoreAt; omega) (by unfold scoreAt; omega)
  induction t with
  | zero => rfl
  | succ t ih =>
    simpa only [Nat.add_assoc] using (step t (by omega)).trans (ih (by omega))

private def nonnegativeRuns (col : BandColumn) (k : ℕ) : ℕ → List Selection → Bool
  | start, [] => start == 99
  | start, a::rest =>
    let stop := Selection.stop a
    let p := (col.band (Selection.index a)).point
    let worst := if 0 ≤ p.hard then start else stop-1
    decide (start < stop ∧ stop ≤ 99 ∧ 0 ≤ prefixNumerator p k (fastHeight worst)) &&
      nonnegativeRuns col k stop rest

private theorem nonnegativeRuns_sound {col : BandColumn} {k start : ℕ} {runs : List Selection}
    (verified : nonnegativeRuns col k start runs = true) {i : Fin 99} (begins : start ≤ i.val) :
    0 ≤ prefixNumerator (col.band (select i.val runs)).point k ((rowAt i).hi-400) := by
  induction runs generalizing start with
  | nil => have := beq_iff_eq.mp verified; have := i.isLt; omega
  | cons a rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp verified
    obtain ⟨_, fit, good⟩ := of_decide_eq_true head
    by_cases inner : i.val < Selection.stop a
    · rw [select, ite_eq_left inner]
      obtain ⟨lo, hi⟩ := height_bounds begins inner fit
      let p := (col.band (Selection.index a)).point
      change 0 ≤ prefixNumerator p k (fastHeight (if 0 ≤ p.hard then start else Selection.stop a-1)) at good
      change 0 ≤ prefixNumerator p k ((rowAt i).hi-400)
      split at good
      · rename_i nonneg
        have rise := mul_nonneg (sub_nonneg.mpr (show (fastHeight start:ℤ) ≤ ((rowAt i).hi-400:ℕ) by exact_mod_cast lo)) nonneg
        unfold prefixNumerator at good ⊢
        nlinarith only [rise, good]
      · rename_i neg
        have fall := mul_nonneg (sub_nonneg.mpr (show (((rowAt i).hi-400:ℕ):ℤ) ≤ fastHeight (Selection.stop a-1) by exact_mod_cast hi))
          (neg_nonneg.mpr (le_of_not_ge neg))
        unfold prefixNumerator at good ⊢
        nlinarith only [fall, good]
    · rw [select, ite_eq_right inner]
      exact ih tail (Nat.le_of_not_gt inner)

def prefixPositive (k : ℕ) : Bool :=
  nonnegativeRuns (headColumn k) k 0 (prefixRuns (k-prefixFirst))

theorem prefixNumerator_nonneg_of_check (i : Fin 99) {k : ℕ} (checked : prefixPositive k = true) :
    0 ≤ prefixNumerator (prefixPoint i k) k ((rowAt i).hi-400) :=
  nonnegativeRuns_sound checked (Nat.zero_le _)

#print axioms principalChoice_domination
#print axioms prefixNumerator_nonneg_of_check

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

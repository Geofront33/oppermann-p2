module

public import LegendreP2.NestedChoiceDefs
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace LegendreP2.NestedSupportCount
open Finset CompletePrimes

/-- Positive masses of further selections of even (false) or odd (true)
cardinality, from actual, score-ordered prime blocks. -/
noncomputable def weighted : ℕ → Bool → Bool → ℕ → ℝ
  | 0,_,e,_ => if e then 0 else 1
  | q+1,b,e,s => ∑ T ∈ (bucket (q+1)).powerset,
      if room b s (q+1) T.card then (∏ p ∈ T,(p:ℝ)⁻¹) *
        weighted q (next b T.card) (next e T.card) (s+T.card*(q+1)) else 0

theorem weighted_nonneg (q b e s) : 0 ≤ weighted q b e s := by
  induction q generalizing b e s with
  | zero => cases e <;> norm_num [weighted]
  | succ q ih =>
    rw [weighted]
    apply sum_nonneg
    intro T _
    split
    · exact mul_nonneg (prod_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))) (ih ..)
    · exact le_rfl

end LegendreP2.NestedSupportCount

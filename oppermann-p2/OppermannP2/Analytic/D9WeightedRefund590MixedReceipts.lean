import OppermannP2.Analytic.D9WeightedRefund590Mixed

/-! Short checked prefixes at the shared physical refund addresses. -/

namespace OppermannP2.D9Terminal.UnitComplement

open Finset

private theorem rowCredit_mono (z bitCut a J Y i : ℕ) {small large : ℕ} (order : small≤large) :
    rowCredit z bitCut a J Y small i ≤ rowCredit z bitCut a J Y large i := by
  unfold rowCredit
  simp only [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  exact sum_le_sum_of_subset (range_subset_range.mpr order)

theorem prefix_credit_le (z bitCut a J Y rows cols : ℕ) (take : ℕ→ℕ) :
    (∑ i∈Ico 0 rows,rowCredit z bitCut a J Y (min cols (take i)) i) ≤
      ∑ i∈range rows,rowCredit z bitCut a J Y cols i := by
  rw [Nat.Ico_zero_eq_range]
  exact sum_le_sum fun i _ => rowCredit_mono z bitCut a J Y i (min_le_left _ _)

end OppermannP2.D9Terminal.UnitComplement

namespace OppermannP2.D9Terminal.H590Analytic

open Finset LegendreP2 SievePointwise
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)
open private refund_mono from OppermannP2.Analytic.D9TerminalPairs

theorem mixed_refund_from_prefix {n A a J₀ J Y δ rows cols G : ℕ}
    (large : 2^48≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (lo : 2^2360≤((n+1)^2-1)^4) (physical : 2^a≤((n+1)^2-1)^4)
    (past : a≤2604) (fit : 256+rows≤384) (yp : 0<Y) (jy : Y≤J₀)
    (gap : J₀+1153=2361+Y+δ) (higher : J₀≤J) (take : ℕ→ℕ)
    (quote : G≤∑ i∈Ico 0 rows,UnitComplement.rowCredit 256 70 a J₀ Y (min cols (take i)) i) :
    ((77062170577*1153*(696+δ)/(Y*696)+G:ℕ):ℝ)*Y*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J Y m := by
  have prior := mixed_refund large one side lo physical past fit yp jy gap
    (quote.trans (UnitComplement.prefix_credit_le 256 70 a J₀ Y rows cols take))
  refine prior.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun m _ => ?_)) (by positivity))
  exact mul_le_mul_of_nonneg_left (refund_mono (Nat.cast_le.mpr higher) Y m) (le_max_left _ _)

#print axioms mixed_refund_from_prefix

end OppermannP2.D9Terminal.H590Analytic

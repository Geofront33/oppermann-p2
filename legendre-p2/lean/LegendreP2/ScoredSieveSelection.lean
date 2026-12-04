module

public import LegendreP2.ScoredSieveThresholds

@[expose] public section

namespace LegendreP2.ScoredSieve.Design
open NestedConclusion Real
noncomputable section

def capIndex (n : ℕ) := ⌈(NestedModel.u:ℝ)*L n/delta⌉₊

theorem capIndex_bounds {n : ℕ} (bot : 2500≤L n) (top : L n≤8900) :
    1788≤capIndex n ∧ capIndex n≤6369 := by
  have h : (1788:ℝ)≤(NestedModel.u:ℝ)*L n/delta := by
    apply (le_div_iff₀ delta_pos).mpr
    norm_num [delta,NestedModel.u]
    linarith only [bot,Real.log_two_lt_d9]
  have h' : (NestedModel.u:ℝ)*L n/delta≤6369 := by
    apply (div_le_iff₀ delta_pos).mpr
    norm_num [delta,NestedModel.u]
    linarith only [top,Real.log_two_gt_d9]
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _),Nat.ceil_le.mpr h'⟩

theorem enclosing_of_cap {n lo hi : ℕ} (hL : 0≤L n) (left : lo≤capIndex n) (right : capIndex n≤hi) :
    enclosing n lo hi := by
  let t:=(NestedModel.u:ℝ)*L n/delta
  have t0 : 0≤t := div_nonneg (mul_nonneg (by norm_num [NestedModel.u]) hL) delta_pos.le
  have ct : t≤(capIndex n:ℝ) := Nat.le_ceil _
  have ct' : (capIndex n:ℝ)<t+1 := Nat.ceil_lt_add_one t0
  refine ⟨?_,ct.trans (Nat.cast_le.mpr right)⟩
  by_cases z : lo=0
  · simpa [z] using t0
  · rw [Nat.cast_sub (by omega : 1≤lo),Nat.cast_one]
    have lt : (lo:ℝ)<t+1 := (Nat.cast_le.mpr left).trans_lt ct'
    change (lo:ℝ)-1≤t
    linarith

end
end LegendreP2.ScoredSieve.Design

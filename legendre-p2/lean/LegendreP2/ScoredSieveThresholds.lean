module

public import LegendreP2.ScoredSieveDesign
import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

namespace LegendreP2.ScoredSieve.Design
open Rosser.Groups NestedConclusion Real Finset
noncomputable section

def enclosing (n lo hi : ℕ) : Prop :=
  ((lo-1:ℕ):ℝ)≤(NestedModel.u:ℝ)*L n/delta ∧ (NestedModel.u:ℝ)*L n/delta≤hi

theorem prime_cap {n lo hi : ℕ} (bounds : enclosing n lo hi) : (z n)^4≤(2:ℝ)^hi := by
  have h := (div_le_iff₀ delta_pos).mp bounds.2
  unfold delta at h
  rw [z,←Real.exp_nat_mul,←Real.exp_log (by norm_num : 0<(2:ℝ)) ,←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  norm_num
  linarith

private theorem ratio {k : ℕ} : scale k/(NestedModel.u:ℝ)=(k:ℝ)/U := by
  rw [←u_scale]; unfold scale
  field_simp [den_pos.ne']

private theorem floor_window {n lo hi a b : ℕ} {x : ℝ} (hL : 0≤L n)
    (bounds : enclosing n lo hi) (lower : scale a≤x) (upper : x≤scale b) :
    (lo-1)*a/U≤⌊x*L n/delta⌋₊ ∧ ⌊x*L n/delta⌋₊≤hi*b/U := by
  let t := (NestedModel.u:ℝ)*L n/delta
  have uPos : (0:ℝ)<(NestedModel.u:ℝ) := by norm_num [NestedModel.u]
  have id (k : ℕ) : scale k*L n/delta=t*((k:ℝ)/U) := by
    rw [←ratio]
    dsimp [t]
    field_simp [uPos.ne']
  have orig : ((lo-1:ℕ):ℝ)≤t ∧ t≤hi := bounds
  have ltReal : (((lo-1)*a:ℕ):ℝ)/U≤x*L n/delta := calc
    _ = ((lo-1:ℕ):ℝ)*((a:ℝ)/U) := by rw [Nat.cast_mul];ring
    _ ≤ t*((a:ℝ)/U) := mul_le_mul_of_nonneg_right orig.1 (by positivity)
    _ = _ := (id a).symm
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right lower hL) delta_pos.le
  have gtReal : x*L n/delta≤((hi*b:ℕ):ℝ)/U := calc
    _ ≤ scale b*L n/delta := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right upper hL) delta_pos.le
    _ = _ := id b
    _ ≤ (hi:ℝ)*((b:ℝ)/U) := mul_le_mul_of_nonneg_right orig.2 (by positivity)
    _ = _ := by rw [Nat.cast_mul];ring
  exact ⟨by simpa only [Nat.floor_div_eq_div] using Nat.floor_mono ltReal,
    by simpa only [Nat.floor_div_eq_div] using Nat.floor_mono gtReal⟩

theorem base_window {n lo hi : ℕ} (hL : 0≤L n) (bounds : enclosing n lo hi) :
    (lo-1)*Gnum/U≤baseLevel n ∧ baseLevel n≤hi*Gnum/U :=
  floor_window hL bounds g_scale.le g_scale.ge

theorem mark_window {n lo hi p k : ℕ} (hL : 0≤L n) (bounds : enclosing n lo hi)
    (hk : k<1024) (loc : scale (left k)≤time n p ∧ time n p≤scale (right k)) :
    (lo-1)*raw (right k)/U≤markLevel n p ∧ markLevel n p≤hi*raw (left k)/U := by
  obtain ⟨_,h1,h2,_⟩:=cells hk
  apply floor_window hL bounds
  · rw [scale_raw h2];exact height_anti loc.2
  · rw [scale_raw (h1.le.trans h2)];exact height_anti loc.1

end
end LegendreP2.ScoredSieve.Design

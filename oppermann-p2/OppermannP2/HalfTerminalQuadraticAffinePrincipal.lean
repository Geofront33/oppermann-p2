import OppermannP2.HalfTerminalQuadraticHeadBlockDebit

/-! Sum directed charges from signed affine numerators. All rows can share
the weighted coefficients before applying one final height division. -/

namespace OppermannP2.HalfTerminalQuadratic.HeadAffineBounds

open Finset
open LegendreP2.Elementary (up)
open private le_up_mul from LegendreP2.Elementary
open private up_eq_ceil from OppermannP2.HalfTerminalQuadraticHeadBlockDebit

set_option Elab.async false

theorem up_rescale (x : ℕ) {d scale : ℕ} (dp : 0 < d) (sp : 0 < scale) :
    up (x*scale) (d*scale) = up x d := by
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul (Nat.mul_pos dp sp)).mpr
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.mul_le_mul_right scale (le_up_mul x d dp)
  · apply (ceilDiv_le_iff_le_mul dp).mpr
    apply Nat.le_of_mul_le_mul_right _ sp
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      le_up_mul (x*scale) (d*scale) (Nat.mul_pos dp sp)

/-- Raising the per-unit weight at a common scale preserves directed charging. -/
theorem up_of_raised_weight (fee numerator : ℕ) {denom scale : ℕ}
    (dp : 0 < denom) (sp : 0 < scale) :
    up (fee*numerator) denom ≤ up (fee*up (scale*numerator) denom) scale := by
  let mass := up (scale*numerator) denom
  let charge := up (fee*mass) scale
  apply (ceilDiv_le_iff_le_mul dp).mpr
  change fee*numerator ≤ denom*charge
  apply Nat.le_of_mul_le_mul_left _ sp
  calc
    scale*(fee*numerator) = fee*(scale*numerator) := by ring
    _ ≤ fee*(mass*denom) := Nat.mul_le_mul_left _ (le_up_mul _ _ dp)
    _ = denom*(fee*mass) := by ring
    _ ≤ denom*(charge*scale) := Nat.mul_le_mul_left _ (le_up_mul _ _ sp)
    _ = scale*(denom*charge) := by ring

theorem sum_up_le (count : ℕ) (parts : ℕ → ℕ) {scale : ℕ} (sp : 0 < scale) :
    (∑ j ∈ range count, up (parts j) scale) ≤ up (∑ j ∈ range count, parts j) scale+(count-1) := by
  have joined : (∑ j ∈ range count, (parts j:ℝ)/scale) =
      ((∑ j ∈ range count, parts j:ℕ):ℝ)/scale := by rw [Nat.cast_sum,sum_div]
  have guard := sum_ceil_le count (fun j => (parts j:ℝ)/scale)
  rw [joined,← up_eq_ceil _ sp] at guard
  simp only [← up_eq_ceil _ sp,← Nat.cast_sum] at guard
  exact_mod_cast guard

/-- Each fee may round upward once, and each weighted term may round upward once.
The first errors contribute the sum of the weights; the second contribute at most the number of terms. -/
theorem affine_principal_cap (count : ℕ) (hard intercept : ℕ → ℤ) (weight : ℕ → ℕ)
    {height scale : ℕ} (hp : 0 < height) (sp : 0 < scale)
    (nonnegative : ∀ j ∈ range count, 0 ≤ (height:ℤ)*hard j+intercept j) :
    (∑ j ∈ range count, up (up (((height:ℤ)*hard j+intercept j).toNat) height*weight j) scale) ≤
      up ((((∑ j ∈ range count, hard j*(weight j:ℤ))+((∑ j ∈ range count, weight j:ℕ):ℤ))*height+
        ∑ j ∈ range count, intercept j*(weight j:ℤ)).toNat) (scale*height)+count := by
  let N := fun j => (height:ℤ)*hard j+intercept j
  let charge := fun j => up (N j).toNat height*weight j
  let A := ∑ j ∈ range count, hard j*(weight j:ℤ)
  let B := ∑ j ∈ range count, intercept j*(weight j:ℤ)
  let W := ∑ j ∈ range count, weight j
  let total := ((A+(W:ℤ))*(height:ℤ)+B).toNat
  have term (j : ℕ) (used : j ∈ range count) :
      (height:ℤ)*(charge j:ℤ) ≤ (N j+height)*(weight j:ℤ) := by
    have bound := Nat.div_mul_le_self ((N j).toNat+height-1) height
    change up (N j).toNat height*height ≤ (N j).toNat+height-1 at bound
    have loose : up (N j).toNat height*height ≤ (N j).toNat+height :=
      bound.trans (Nat.sub_le _ _)
    have cast : (height:ℤ)*(up (N j).toNat height:ℤ) ≤ N j+height := by
      have numer : ((N j).toNat:ℤ) = N j := Int.toNat_of_nonneg (nonnegative j used)
      have lift : (up (N j).toNat height:ℤ)*(height:ℤ) ≤ ((N j).toNat:ℤ)+height := by
        exact_mod_cast loose
      rw [mul_comm]
      simpa only [numer] using lift
    calc
      _ = ((height:ℤ)*(up (N j).toNat height:ℤ))*(weight j:ℤ) := by
        unfold charge
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right cast (Int.natCast_nonneg _)
  have expanded : (∑ j ∈ range count, (N j+height)*(weight j:ℤ)) = (A+W)*height+B := by
    calc
      _ = ∑ j ∈ range count,
          (((weight j:ℤ)+hard j*weight j)*(height:ℤ)+intercept j*weight j) := by
        apply sum_congr rfl
        intro j _
        unfold N
        ring
      _ = _ := by
        simp only [W,A,B,sum_add_distrib,← sum_mul,← Nat.cast_sum]
        ring
  have sum_bound : height*(∑ j ∈ range count, charge j) ≤ total := by
    have joined := sum_le_sum term
    rw [expanded,← mul_sum,← Nat.cast_sum,← Nat.cast_mul] at joined
    simpa only [Int.toNat_natCast] using Int.toNat_le_toNat joined
  have weighted : up (∑ j ∈ range count, charge j) scale ≤ up total (scale*height) := by
    apply (ceilDiv_le_iff_le_mul sp).mpr
    apply Nat.le_of_mul_le_mul_left _ hp
    exact sum_bound.trans (by
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
        le_up_mul total (scale*height) (Nat.mul_pos sp hp))
  exact (sum_up_le count charge sp).trans (Nat.add_le_add weighted (Nat.sub_le _ _))

#print axioms up_rescale
#print axioms up_of_raised_weight
#print axioms affine_principal_cap

end OppermannP2.HalfTerminalQuadratic.HeadAffineBounds

import TiedFoldExpGridMass

/-! Turn the two checked finite integer receipts into real reciprocal-power
bounds for any finite subset of the tied-prime support below 2^16. -/

namespace OppermannP2.ScoreSieveCoprime.ExpGrid

open Finset Real
open ScoreGroupedFourierArithmetic (roundUp)
open ScoreGroupedFourierEnvelope (roundUp_le_cast)

private theorem reciprocal_price {p r d k : ℕ} (rPos : 0<r) (degree : 0<d)
    (rootBound : r^d ≤ p^k) :
    (p:ℝ)^(-(k:ℝ)/d) ≤ (roundUp massScale r:ℝ)/massScale := by
  have dPos : (0:ℝ)<d := by exact_mod_cast degree
  have rp : (0:ℝ)<r := by exact_mod_cast rPos
  have powered : (r:ℝ)^(d:ℝ) ≤ ((p:ℝ)^((k:ℝ)/d))^(d:ℝ) := by
    rw [←rpow_mul (Nat.cast_nonneg p),div_mul_cancel₀ _ dPos.ne',rpow_natCast,rpow_natCast]
    exact_mod_cast rootBound
  have root := (rpow_le_rpow_iff rp.le (by positivity : 0 ≤ (p:ℝ)^((k:ℝ)/d)) dPos).mp powered
  have rounded := roundUp_le_cast massScale r rPos
  calc
    _ = ((p:ℝ)^((k:ℝ)/d))⁻¹ := by rw [neg_div,rpow_neg (Nat.cast_nonneg p)]
    _ ≤ (r:ℝ)⁻¹ := (inv_le_inv₀ (rp.trans_le root) rp).mpr root
    _ = ((massScale:ℝ)/r)/massScale := by
      have nonzero : (massScale:ℝ) ≠ 0 := by norm_num [massScale]
      field_simp [nonzero,rp.ne']
    _ ≤ _ := div_le_div_of_nonneg_right rounded (Nat.cast_nonneg _)

private theorem price32_sound {p : ℕ} (positive : 0 < p) :
    (p:ℝ)^(-(3/2):ℝ) ≤ (price32 p:ℝ)/massScale := by
  have rootPositive := Nat.sqrt_pos.mpr (pow_pos positive 3)
  simpa only [price32,roundUp,neg_div,Nat.cast_ofNat] using
    (reciprocal_price (d:=2) (k:=3) rootPositive (by decide) (Nat.sqrt_le' (p^3)))

private theorem price94_sound {p : ℕ} (positive : 0 < p) :
    (p:ℝ)^(-(9/4):ℝ) ≤ (price94 p:ℝ)/massScale := by
  have rootPositive := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (pow_pos positive 9))
  have twice := Nat.pow_le_pow_left (Nat.sqrt_le' (Nat.sqrt (p^9))) 2
  rw [←pow_mul] at twice
  simpa only [price94,roundUp,neg_div,Nat.cast_ofNat] using
    (reciprocal_price (d:=4) (k:=9) rootPositive (by decide) (twice.trans (Nat.sqrt_le' (p^9))))

private theorem finite_tied_mass {S : Finset ℕ} {moment : ℝ} {price : ℕ→ℕ}
    (support : ∀ p∈S, TiedPrime p ∧ p<limit)
    (point : ∀ p : ℕ, 0<p → (p:ℝ)^(-moment) ≤ (price p:ℝ)/massScale) :
    (∑ p∈S,(p:ℝ)^(-moment)) ≤ (sumOverBins price bins startEdge:ℝ)/massScale := by
  calc
    _ ≤ ∑ p∈S,(price p:ℝ)/massScale := sum_le_sum (fun p hp => point p (support p hp).1.2.1.pos)
    _ = ((∑ p∈S,price p):ℝ)/massScale := by simp only [div_eq_mul_inv,sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast finiteTied_ticks price support) (Nat.cast_nonneg _)

theorem finite_mass32 {S : Finset ℕ} (support : ∀ p∈S, TiedPrime p ∧ p<limit) :
    (∑ p∈S,(p:ℝ)^(-(3/2):ℝ)) ≤ (789666794457905:ℝ)/massScale := by
  have bound := finite_tied_mass (moment:=3/2) (price:=price32) support (fun _ => price32_sound)
  rwa [ticks32] at bound

theorem finite_mass94 {S : Finset ℕ} (support : ∀ p∈S, TiedPrime p ∧ p<limit) :
    (∑ p∈S,(p:ℝ)^(-(9/4):ℝ)) ≤ (493505505619:ℝ)/massScale := by
  have bound := finite_tied_mass (moment:=9/4) (price:=price94) support (fun _ => price94_sound)
  rwa [ticks94] at bound

#print axioms finite_mass32
#print axioms finite_mass94

end OppermannP2.ScoreSieveCoprime.ExpGrid

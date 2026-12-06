import OppermannP2.Analytic.D9RunInteger
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Pool the physical modulus densities in a run before evaluating a
concave rectangle charge. The integer weights have a common denominator. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget

theorem weighted_density_bound {ι : Type*} (s : Finset ι)
    (w density : ι → ℝ) {charge : ℝ → ℝ} {cap : ℝ}
    (weight_nonneg : ∀ i ∈ s, 0 ≤ w i) (total_pos : 0 < ∑ i ∈ s, w i)
    (density_nonneg : ∀ i ∈ s, 0 ≤ density i)
    (concave : ConcaveOn ℝ (Set.Ici 0) charge) (monotone : MonotoneOn charge (Set.Ici 0))
    (fits : (∑ i ∈ s, w i * density i) ≤ cap * (∑ i ∈ s, w i)) :
    (∑ i ∈ s, w i * charge (density i)) ≤ charge cap * (∑ i ∈ s, w i) := by
  let total := ∑ i ∈ s, w i
  have mean_nonneg : 0 ≤ total⁻¹ * (∑ i ∈ s, w i * density i) :=
    mul_nonneg (inv_nonneg.mpr total_pos.le)
      (sum_nonneg fun i hi => mul_nonneg (weight_nonneg i hi) (density_nonneg i hi))
  have mean_le : total⁻¹ * (∑ i ∈ s, w i * density i) ≤ cap := by
    rw [mul_comm, ←div_eq_mul_inv]
    exact (div_le_iff₀ total_pos).mpr fits
  have jensen := concave.le_map_centerMass weight_nonneg total_pos
    (fun i hi => show density i ∈ Set.Ici (0 : ℝ) from density_nonneg i hi)
  simp only [Finset.centerMass, smul_eq_mul, Function.comp_apply] at jensen
  have upper := jensen.trans (monotone mean_nonneg (mean_nonneg.trans mean_le) mean_le)
  rw [mul_comm total⁻¹, ←div_eq_mul_inv] at upper
  exact (div_le_iff₀ total_pos).mp upper

def densityWeight (count k : ℕ) : ℕ := 177^k * 250^(count-1-k)

private theorem densityWeight_cast {count k : ℕ} (live : k<count) :
    (densityWeight count k : ℝ) / (250:ℝ)^(count-1) = (177/250:ℝ)^k := by
  have powers : k+(count-1-k)=count-1 := by omega
  unfold densityWeight
  push_cast
  rw [div_pow, ←powers, pow_add]
  have hk : (250:ℝ)^k ≠ 0 := by positivity
  have remain : (250:ℝ)^(count-1-k) ≠ 0 := by positivity
  field_simp
  congr 1
  omega

def densityFits (density : ℕ → ℕ) (count cap : ℕ) : Prop :=
  (∑ k ∈ range count, densityWeight count k * density k) ≤
    cap * (∑ k ∈ range count, densityWeight count k)

theorem geometric_density_bound {count cap : ℕ} (density : ℕ → ℕ)
    {charge : ℝ → ℝ} (positive : 0<count)
    (concave : ConcaveOn ℝ (Set.Ici 0) charge) (monotone : MonotoneOn charge (Set.Ici 0))
    (fits : densityFits density count cap) :
    (∑ k ∈ range count, (177/250:ℝ)^k * charge (value (density k))) ≤
      charge (value cap) * (∑ k ∈ range count, (177/250:ℝ)^k) := by
  let scale : ℝ := (250:ℝ)^(count-1)
  have scale_pos : 0<scale := by dsimp [scale]; positivity
  let w (k : ℕ) : ℝ := (177/250:ℝ)^k
  have nonneg (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  have total_pos : 0 < ∑ k ∈ range count, w k := by
    apply sum_pos' (fun k _ => nonneg k)
    exact ⟨0,mem_range.mpr positive,by simp [w]⟩
  have weight (k : ℕ) (h : k ∈ range count) : (densityWeight count k : ℝ) = w k * scale :=
    (div_eq_iff scale_pos.ne').mp (densityWeight_cast (mem_range.mp h))
  have source :
      (∑ k ∈ range count, (densityWeight count k : ℝ) * density k) ≤
        (cap : ℝ) * (∑ k ∈ range count, (densityWeight count k : ℝ)) := by
    unfold densityFits at fits
    exact_mod_cast fits
  have expand : (∑ k ∈ range count, (densityWeight count k : ℝ)) =
      (∑ k ∈ range count, w k) * scale := by
    rw [sum_mul]
    exact sum_congr rfl weight
  have expandDensity : (∑ k ∈ range count, (densityWeight count k : ℝ) * density k) =
      (∑ k ∈ range count, w k * (density k : ℝ)) * scale := by
    rw [sum_mul]
    apply sum_congr rfl
    intro k h
    rw [weight k h]
    ring
  rw [expand,expandDensity,←mul_assoc] at source
  have average := (mul_le_mul_iff_left₀ scale_pos).mp source
  refine weighted_density_bound (range count) w (fun k => value (density k))
    (fun k _ => nonneg k) total_pos (fun k _ => by unfold value; positivity)
    concave monotone ?_
  unfold value
  calc
    _ = (∑ k ∈ range count, w k * (density k : ℝ)) / (unit : ℝ) := by
      rw [sum_div]
      exact sum_congr rfl (fun _ _ => (mul_div_assoc _ _ _).symm)
    _ ≤ ((cap : ℝ) * (∑ k ∈ range count, w k)) / (unit : ℝ) :=
      div_le_div_of_nonneg_right average (by positivity)
    _ = _ := (div_mul_eq_mul_div _ _ _).symm

theorem concave_density_powers {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ => a*t^(1/2:ℝ) + b*t^(3/4:ℝ) + c*t) := by
  have first := (concaveOn_rpow (p:=(1/2:ℝ)) (by norm_num) (by norm_num)).smul ha
  have second := (concaveOn_rpow (p:=(3/4:ℝ)) (by norm_num) (by norm_num)).smul hb
  have third := (concaveOn_id (convex_Ici (0:ℝ))).smul hc
  exact (first.add second).add third

theorem monotone_density_powers {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    MonotoneOn (fun t : ℝ => a*t^(1/2:ℝ) + b*t^(3/4:ℝ) + c*t) (Set.Ici 0) := by
  intro x hx y _ order
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (rpow_le_rpow hx order (by norm_num)) ha)
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hx order (by norm_num)) hb))
    (mul_le_mul_of_nonneg_left order hc)

theorem sqrt_value_le_of_square {density root : ℕ} (checked : density*unit ≤ root^2) :
    sqrt (value density) ≤ value root := by
  have D : 0≤value density := by unfold value; positivity
  have R : 0≤value root := by unfold value; positivity
  have u : 0<(unit:ℝ) := by positivity
  have square : (density:ℝ)*(unit:ℝ) ≤ (root:ℝ)^2 := by exact_mod_cast checked
  apply le_of_sq_le_sq _ R
  rw [sq_sqrt D]
  unfold value
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos u 2)).mpr
  calc
    (density:ℝ)/(unit:ℝ)*(unit:ℝ)^2 = (density:ℝ)*(unit:ℝ) := by field_simp
    _ ≤ _ := square

theorem geometric_moment_bound {count cap : ℕ} (basis : ℕ → ℝ) (words : ℕ → ℕ)
    (positive : 0<count) (checked : ∀ k<count, basis k ≤ value (words k))
    (fits : densityFits words count cap) :
    (∑ k ∈ range count, (177/250:ℝ)^k * basis k) ≤
      value cap * (∑ k ∈ range count, (177/250:ℝ)^k) := by
  calc
    _ ≤ ∑ k ∈ range count, (177/250:ℝ)^k * value (words k) :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (checked k (mem_range.mp hk)) (by positivity)
    _ ≤ _ := geometric_density_bound words (charge:=id) positive
      (concaveOn_id (convex_Ici _)) (fun _ _ _ _ h => h) fits

theorem geometric_root_density_bound {count cap : ℕ} (density root : ℕ → ℕ)
    (positive : 0<count) (checked : ∀ k<count, density k*unit ≤ (root k)^2)
    (fits : densityFits root count cap) :
    (∑ k ∈ range count, (177/250:ℝ)^k * sqrt (value (density k))) ≤
      value cap * (∑ k ∈ range count, (177/250:ℝ)^k) :=
  geometric_moment_bound _ root positive (fun k hk => sqrt_value_le_of_square (checked k hk)) fits

#print axioms geometric_density_bound
#print axioms concave_density_powers
#print axioms monotone_density_powers
#print axioms geometric_root_density_bound

end OppermannP2.D9CoarseProfile

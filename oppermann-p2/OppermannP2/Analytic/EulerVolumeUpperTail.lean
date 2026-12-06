import OppermannP2.Analytic.EulerVolumeUpperCore
import OppermannP2.Analytic.ExplicitPrimeEstimates
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.EulerVolumeUpper

open Finset Real LegendreP2 LegendreP2.BlockSieve LegendreP2.Cutpoints
open LegendreP2.DusartReduction (D)
open LegendreP2.DyadicPrimeMass (Theta4)
open Volume (sievePrimes sieveVolume mem_sievePrimes sieveVolume_pos)
open ExplicitPrimeEstimates (reciprocal_difference reciprocalRadius reciprocalRadius_antitone)
open private integralRadius negative_log_volume from OppermannP2.Analytic.ExplicitPrimeEstimates
open private extra_bounds from LegendreP2.MertensProduct

private abbrev M : ℕ := 2^22
private abbrev A : ℝ := (M:ℝ)
private abbrev eta : ℝ := 0.000921

private theorem anchor_log : 15.2482 ≤ log A ∧ log A ≤ 15.2493 := by
  rw [show A = (2:ℝ)^22 by norm_num, log_pow]
  constructor <;> linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9]

private theorem sum_open {x : ℝ} (hx : A ≤ x) :
    cumulative ⌊x⌋₊ - cumulative M ≤
      (∑ p ∈ sievePrimes x \ sievePrimes A, (p:ℝ)⁻¹) + 1/A := by
  let R := sievePrimes x \ sievePrimes A
  let T := (Ioc M ⌊x⌋₊).filter Nat.Prime
  have sub : R ⊆ T := by
    intro p hp
    obtain ⟨left,right⟩ := mem_sdiff.mp hp
    obtain ⟨prime,px⟩ := mem_sievePrimes.mp left
    have above : M ≤ p := by exact_mod_cast le_of_not_gt (fun before => right (mem_sievePrimes.mpr ⟨prime,before⟩))
    have strict : M < p := lt_of_le_of_ne above (by
      rintro rfl
      exact (by norm_num : ¬Nat.Prime M) prime)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨strict,Nat.le_floor px.le⟩,prime⟩
  have singleton : T \ R ⊆ {⌊x⌋₊} := by
    intro p hp
    obtain ⟨inside,out⟩ := mem_sdiff.mp hp
    obtain ⟨bounds,prime⟩ := mem_filter.mp inside
    obtain ⟨mp,pfloor⟩ := mem_Ioc.mp bounds
    have away : p ∉ sievePrimes A := by
      intro pa
      have before : p < M := by exact_mod_cast (mem_sievePrimes.mp pa).2
      omega
    have np : ¬(p:ℝ)<x := fun px => out (mem_sdiff.mpr ⟨mem_sievePrimes.mpr ⟨prime,px⟩,away⟩)
    have pf : ⌊x⌋₊ ≤ p := Nat.floor_le_of_le (le_of_not_gt np)
    simpa only [mem_singleton] using le_antisymm pfloor pf
  have ht : M ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hb := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹) singleton
    (fun _ _ _ => by positivity)
  rw [sum_singleton] at hb
  have hInv := inv_anti₀ (show (0:ℝ)<A by norm_num) (show A ≤ (⌊x⌋₊:ℝ) by exact_mod_cast ht)
  change cumulative ⌊x⌋₊-cumulative M ≤ (∑ p ∈ R, (p:ℝ)⁻¹)+1/A
  rw [← PrimeMass.bin_eq ht]
  rw [←sum_sdiff sub]
  simp only [one_div]
  linarith only [hb,hInv]

private theorem tail_factor (h : Theta4) {x : ℝ} (hx : A ≤ x) :
    V (sievePrimes x \ sievePrimes A) * log x ≤ log A * exp eta := by
  let R := sievePrimes x \ sievePrimes A
  have la : 0 < log A := (by norm_num : (0:ℝ)<15.2482).trans_le anchor_log.1
  have lx := la.trans_le (log_le_log (by norm_num : 0<A) hx)
  have prime (p : ℕ) (hp : p ∈ R) : p.Prime := (mem_sievePrimes.mp (mem_sdiff.mp hp).1).1
  have v := V_pos prime
  have mass := sum_open hx
  have reciprocal := (abs_le.mp (reciprocal_difference h (by norm_num : (2:ℝ)≤A)
    ((by norm_num : (4:ℝ)≤15.2482).trans anchor_log.1) hx)).1
  unfold D at reciprocal
  rw [Nat.floor_natCast] at reciprocal
  have err := reciprocalRadius_antitone (by norm_num : (0:ℝ)<15.2482) anchor_log.1
  have small : reciprocalRadius (log A)+1/A ≤ eta := by
    refine (add_le_add err (le_refl (1/A))).trans ?_
    norm_num [reciprocalRadius, integralRadius]
  have plus : 0 ≤ ∑ p ∈ R, MertensProduct.extra p :=
    sum_nonneg (fun p hp => (extra_bounds (prime p hp)).1)
  have model := negative_log_volume R prime
  have lowerMass : log (log x)-log (log A)-eta ≤ ∑ p ∈ R, (p:ℝ)⁻¹ := by
    change _ ≤ (∑ p ∈ R, (p:ℝ)⁻¹) + 1/A at mass
    have ordered : log (log x)-log (log A)-reciprocalRadius (log A) ≤
        cumulative ⌊x⌋₊-cumulative M := by linear_combination reciprocal
    calc
      _ ≤ log (log x)-log (log A)-(reciprocalRadius (log A)+1/A) := sub_le_sub_left small _
      _ = log (log x)-log (log A)-reciprocalRadius (log A)-1/A := by ring
      _ ≤ cumulative ⌊x⌋₊-cumulative M-1/A := sub_le_sub_right ordered _
      _ ≤ _ := (sub_le_iff_le_add).mpr mass
  have scaled : log (V R * log x / log A) ≤ eta := by
    rw [log_div (mul_ne_zero v.ne' lx.ne') la.ne', log_mul v.ne' lx.ne']
    have upperMass : (∑ p ∈ R, (p:ℝ)⁻¹) ≤ -log (V R) := by
      rw [model]
      exact le_add_of_nonneg_right plus
    have reordered := (sub_le_iff_le_add).mp (lowerMass.trans upperMass)
    calc
      _ = log (V R)+(log (log x)-log (log A)) := by ring
      _ ≤ log (V R)+(-log (V R)+eta) := add_le_add (le_refl _) reordered
      _ = _ := by ring
  have result := exp_le_exp.mpr scaled
  rw [exp_log (div_pos (mul_pos v lx) la)] at result
  change V R * log x ≤ log A * exp eta
  exact ((div_le_iff₀ la).mp result).trans_eq (mul_comm ..)

theorem tail (h : Theta4) (base : (productScale:ℝ)*sieveVolume A ≤ 42447883615155861)
    {x : ℝ} (hx : A ≤ x) : sieveVolume x * (log x+1/2000) < 281/500 := by
  let R := sievePrimes x \ sievePrimes A
  have sub : sievePrimes A ⊆ sievePrimes x := fun p hp =>
    mem_sievePrimes.mpr ⟨(mem_sievePrimes.mp hp).1,(mem_sievePrimes.mp hp).2.trans_le hx⟩
  have join : sieveVolume x = sieveVolume A * V R := by
    unfold sieveVolume V
    rw [←prod_union disjoint_sdiff,union_sdiff_of_subset sub]
  have plus := volume_antitone hx
  have order := tail_factor h hx
  have bound : exp eta ≤ (1-eta)⁻¹ := by
    have lo : (0:ℝ)<1-eta := by norm_num
    have e : (exp (-eta))⁻¹ ≤ (1-eta)⁻¹ :=
      inv_anti₀ lo (by linarith only [Real.add_one_le_exp (-eta)])
    simpa only [exp_neg, inv_inv] using e
  have expLog : log A * exp eta ≤ 15.2493*(1-eta)⁻¹ :=
    mul_le_mul anchor_log.2 bound (exp_nonneg _) (by norm_num)
  have ht : sieveVolume x * log x ≤ sieveVolume A * (15.2493*(1-eta)⁻¹) := by
    rw [join,mul_assoc]
    exact mul_le_mul_of_nonneg_left (order.trans expLog) (sieveVolume_pos A).le
  have hb : sieveVolume A ≤ 42447883615155861/productScale := by
    rw [mul_comm] at base
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<productScale)).mpr base
  calc
    _ = sieveVolume x*log x + sieveVolume x*(1/2000) := by ring
    _ ≤ sieveVolume A*(15.2493*(1-eta)⁻¹) + sieveVolume A*(1/2000) :=
      add_le_add ht (mul_le_mul_of_nonneg_right plus (by norm_num))
    _ ≤ (42447883615155861/productScale:ℝ)*(15.2493*(1-eta)⁻¹) +
        (42447883615155861/productScale:ℝ)*(1/2000) :=
      add_le_add (mul_le_mul_of_nonneg_right hb (by norm_num)) (mul_le_mul_of_nonneg_right hb (by norm_num))
    _ < _ := by norm_num

end OppermannP2.EulerVolumeUpper

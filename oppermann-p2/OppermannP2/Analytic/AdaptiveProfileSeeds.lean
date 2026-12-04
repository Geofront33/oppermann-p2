import OppermannP2.Analytic.AdaptiveProfiles
import LegendreP2.Grid

/-! Initial fixed-point profiles for the ordinary and deficit-weighted
adaptive recurrences. The initial word scale is 2^43. The subsequent
`AdaptiveProfiles.profile` already takes coefficients in units of 2^48. -/

namespace OppermannP2.AdaptiveProfileSeeds

open Finset Real LegendreP2 DyadicRosserSchedule
open AdaptiveProfiles AdaptiveReplay AdaptiveWords
open DeficitSupport (slackPrice slackPrice_nonneg)

/-- The common denominator of the archived support profile and Grid. -/
private theorem grid_scale : (Grid.Q:ℝ) = (2:ℝ)^43 := by norm_num [Grid.Q]

private theorem grid_upper (z : ℤ) :
    (2:ℝ)^((z:ℝ)/128) ≤ profileValue (Grid.upper z) := by
  have h := Grid.upper_bound z
  unfold profileValue
  rw [←grid_scale]
  apply (le_div_iff₀ (by norm_num [Grid.Q] : (0:ℝ) < Grid.Q)).mpr
  simpa only [Cutpoints.edge, mul_comm] using h

/-- The exact word written by `AdaptiveModel` for `slack=k` and
`level=j`, in either sign lane. -/
def ordinary (k : ℕ) (_ : Bool) (j : ℕ) : ℕ :=
  if j ≤ 4*k then
    if 4*k-j ≥ 4 then 2*Grid.Q else Grid.upper (128*(k:ℤ)-32*(j:ℤ))
  else 0

/-- The two rates of the archive's deficit profile. -/
noncomputable def rate (strong : Bool) : ℝ := (AdaptiveMoments.degree strong:ℝ)/4

private def factorExponent (strong : Bool) (j : ℕ) : ℤ :=
  if strong then -128*(j:ℤ) else -64*(j:ℤ)

/-- This ceiling is at the profile scale. The multiplication inside
`stepProfile` subsequently uses the coefficient scale. -/
def profileProduct (u v : ℕ) : ℕ := Elementary.up (u*v) Grid.Q

/-- The exact word written by `DeficitSupportModel`, with `strong=false`
for μ=1/2 and `strong=true` for μ=1. -/
def deficit (strong : Bool) (k : ℕ) (b : Bool) (j : ℕ) : ℕ :=
  if j ≤ 4*k then profileProduct (ordinary k b j) (Grid.upper (factorExponent strong j)) else 0

private theorem profileValue_nonneg (a : ℕ) : 0 ≤ profileValue a := by
  unfold profileValue
  positivity

theorem profileProduct_sound (u v : ℕ) :
    profileValue u * profileValue v ≤ profileValue (profileProduct u v) := by
  have h := (ceilDiv_le_iff_le_mul (show 0 < Grid.Q by decide)).mp
    (le_refl ((u*v) ⌈/⌉ Grid.Q))
  have ceil : u*v ≤ Grid.Q*profileProduct u v := by simpa only [profileProduct, Elementary.up,Nat.ceilDiv_eq_add_pred_div] using h
  have q : (0:ℝ) < Grid.Q := by norm_num [Grid.Q]
  have hR : (u:ℝ)*v ≤ (Grid.Q:ℝ)*profileProduct u v := by exact_mod_cast ceil
  unfold profileValue
  rw [←grid_scale]
  apply (le_div_iff₀ q).mpr
  calc
    _ = ((u:ℝ)*v)/(Grid.Q:ℝ) := by field_simp
    _ ≤ _ := (div_le_iff₀ q).mpr (by simpa only [mul_comm] using hR)

/-- Seed inequality for the ordinary profile, including levels outside
the initialized range. In the archive this is used for k=1 through 15. -/
theorem ordinary_seed (k : ℕ) (b : Bool) (j : ℕ) :
    slackPrice 0 k j ≤ profileValue (ordinary k b j) := by
  unfold ordinary slackPrice
  split_ifs with hj cap
  · simp only [neg_zero,zero_mul,rpow_zero,one_mul]
    have h : profileValue (2*Grid.Q) = 2 := by
      unfold profileValue
      rw [←grid_scale,Nat.cast_mul,Nat.cast_ofNat]
      rw [mul_div_assoc, div_self (by norm_num [Grid.Q] : (Grid.Q:ℝ) ≠ 0), mul_one]
    rw [h]
    exact min_le_left ..
  · simp only [neg_zero,zero_mul,rpow_zero,one_mul]
    refine (min_le_right ..).trans ?_
    have e : ((128*(k:ℤ)-32*(j:ℤ):ℤ):ℝ)/128 = (k:ℝ)-j/4 := by push_cast; ring
    simpa only [e] using grid_upper (128*(k:ℤ)-32*(j:ℤ))
  · simp [profileValue]

private theorem factor_upper (strong : Bool) (j : ℕ) :
    (2:ℝ)^(-rate strong*j) ≤ profileValue (Grid.upper (factorExponent strong j)) := by
  have e : ((factorExponent strong j:ℤ):ℝ)/128 = -rate strong*j := by
    cases strong <;> norm_num [factorExponent,rate,AdaptiveMoments.degree] <;> ring
  simpa only [e] using grid_upper (factorExponent strong j)

/-- The exact weighted seed bounds the real residual price. -/
theorem deficit_seed (strong : Bool) (k : ℕ) (b : Bool) (j : ℕ) :
    slackPrice (rate strong) k j ≤ profileValue (deficit strong k b j) := by
  have factor : slackPrice (rate strong) k j = slackPrice 0 k j * (2:ℝ)^(-rate strong*j) := by
    unfold slackPrice
    split_ifs <;> simp [mul_comm]
  unfold deficit
  split_ifs with hj
  · rw [factor]
    exact (mul_le_mul (ordinary_seed k b j) (factor_upper strong j)
      (Real.rpow_nonneg (by norm_num) _) (profileValue_nonneg _)).trans (profileProduct_sound _ _)
  · simp [slackPrice,hj,profileValue]

/-- The last supported slack initializes the same exact words as the
C++ grid, including its one-unit floor at tiny scales. -/
theorem last_slack_sample :
    ordinary 15 true 58 = 12439554048061 ∧
    deficit false 15 true 58 = 23171 ∧ deficit true 15 true 58 = 2 ∧
    ordinary 15 false 60 = 8796093022208 ∧
    deficit false 15 false 60 = 8192 ∧ deficit true 15 false 60 = 1 := by
  decide +kernel

/-- Ordinary coefficients are read from the verified packet with their
native 2^48 denominator. -/
def ordinaryCoefficients : Coefficients := fun v i => (packet v).ell i

/-- Deficit coefficients use the same ordinary cap and the archive's own
moment rounding, also at the 2^48 denominator. -/
def deficitCoefficients (strong : Bool) : Coefficients := fun v i =>
  AdaptiveCoefficients.weighted (packet v) (AdaptiveSmallMoments.archiveMass v strong) i

/-- Fully initialized unweighted support bound for the chosen replay. -/
theorem ordinary_profile (root : ExplicitPrimeEstimates.ThetaRoot) (orders : Orders)
    (k : ℕ) {v : ℕ} (cap : v ≤ 248) (b : Bool) (j : ℕ) :
    AdaptiveSupport.profileWeight (fun p => (p:ℝ)⁻¹) (slackPrice 0 k) j (rows orders v b j) ≤
      profileValue (profile orders ordinaryCoefficients (ordinary k) v b j) := by
  apply profile_sound root orders ordinaryCoefficients (ordinary k) (fun p => inv_nonneg.mpr (Nat.cast_nonneg p))
    (slackPrice_nonneg 0 k) (ordinary_seed k) _ cap b j
  intro s i _ hi hj
  change Elementary.e _ _ _ ≤ _
  rw [←Elementary.coeff_eq]
  exact (AdaptiveCoefficients.packet_sound root hi).coeff i hj

/-- Fully initialized weighted support bound for either deficit rate. -/
theorem deficit_profile (root : ExplicitPrimeEstimates.ThetaRoot) (orders : Orders)
    (strong : Bool) (k : ℕ) {v : ℕ} (cap : v ≤ 248) (b : Bool) (j : ℕ) :
    AdaptiveSupport.profileWeight (AdaptiveMoments.weight strong) (slackPrice (rate strong) k) j
      (rows orders v b j) ≤ profileValue (profile orders (deficitCoefficients strong) (deficit strong k) v b j) :=
  archive_profile_sound root orders strong (deficit strong k)
    (slackPrice_nonneg (rate strong) k) (deficit_seed strong k) cap b j

end OppermannP2.AdaptiveProfileSeeds

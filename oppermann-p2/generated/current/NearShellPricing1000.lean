import NearEnergyShell1000
import D9NonemptyIdentitySplit
import D9CompleteDiagonal1077

/-! The shell factor multiplies the physical complete-kernel diagonal
without changing its off-diagonal transport. -/

namespace OppermannP2.NearShellPricing1000

open Finset Real
open LegendreP2.FullScore (Cell)
open PrefixCrossedMomentsAudit (dyad)
open CompleteSincCorrelation (diagonalFactor)
open ActualMarkedIdentityBox (guardedEnergy)
open D9NonemptyIdentitySplit (boxNorm)
open D9NonemptyIdentity1077 (modeColumns)
open WeightedAreaDiagonal (clipBound rootBound)
open NearEnergyShell1000
open private dyad_add dyad_order dyad_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private clip_coefficient from CompactDiagonalScalar
open scoped Classical

noncomputable section

theorem mode_norm {n M : ℕ} {b P Q : ℝ} {cols : Finset ℕ}
    (plain : 4*(M : ℝ)*guardedEnergy n b (modeColumns n cols false) ≤ P)
    (marked : 4*(M : ℝ)*guardedEnergy n b (modeColumns n cols true) ≤ Q) :
    2*boxNorm n b M cols ≤ sqrt 2*(sqrt P+sqrt Q) := by
  have read (mode : Bool) :
      2*sqrt (2*(M : ℝ)*guardedEnergy n b (modeColumns n cols mode)) =
        sqrt 2*sqrt (4*(M : ℝ)*guardedEnergy n b (modeColumns n cols mode)) := by
    rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (2 : ℝ)*(4*(M : ℝ)*guardedEnergy n b (modeColumns n cols mode)) =
      4*(2*(M : ℝ)*guardedEnergy n b (modeColumns n cols mode)) by ring]
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),show sqrt (4 : ℝ) = 2 by norm_num]
  unfold boxNorm
  rw [mul_add,read false,read true,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (sqrt_le_sqrt plain) (sqrt_le_sqrt marked))
    (sqrt_nonneg _)

theorem collision_scale {h a e ℓ : ℝ} (height : 1000 ≤ h)
    (area : a ≤ e*h) (span : ℓ ≤ e) :
    rootBound (ℓ*h) a h ≤ sqrt (h/1000)*
      sqrt (3.8+0.481*min ((e-ℓ)*(1000*0.6931471808))
        (2.81+max 0 (e-0.5)*(1000*0.6931471808))) := by
  let y := h/1000
  let L := (1000*0.6931471808 : ℝ)
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0 : ℝ) < 1000)).mpr height
  have hp : 0 ≤ h := by linarith only [height]
  have lg : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have hi : log (2 : ℝ) ≤ 0.6931471808 := log_two_lt_d9.le
  have logs : h*0.6931471808 = y*L := by unfold y L; ring
  have first : (a-ℓ*h)*log 2 ≤ y*((e-ℓ)*L) := calc
    _ ≤ ((e-ℓ)*h)*log 2 := mul_le_mul_of_nonneg_right (by linarith only [area]) lg
    _ ≤ ((e-ℓ)*h)*0.6931471808 :=
      mul_le_mul_of_nonneg_left hi (mul_nonneg (sub_nonneg.mpr span) hp)
    _ = y*((e-ℓ)*L) := by linear_combination (e-ℓ)*logs
  have m : max 0 (a-h/2) ≤ max 0 (e-0.5)*h := by
    rw [max_mul_of_nonneg _ _ hp,zero_mul]
    exact max_le_max le_rfl (by linarith only [area])
  have second : 2.81+max 0 (a-h/2)*log 2 ≤ y*(2.81+max 0 (e-0.5)*L) := by
    have bound : max 0 (a-h/2)*log 2 ≤ y*(max 0 (e-0.5)*L) := calc
      _ ≤ (max 0 (e-0.5)*h)*log 2 := mul_le_mul_of_nonneg_right m lg
      _ ≤ (max 0 (e-0.5)*h)*0.6931471808 :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = y*(max 0 (e-0.5)*L) := by linear_combination (max 0 (e-0.5))*logs
    nlinarith only [bound,y1]
  have combined := min_le_min first second
  rw [← mul_min_of_nonneg _ _ (zero_le_one.trans y1)] at combined
  unfold rootBound
  change _ ≤ sqrt y*sqrt (3.8+0.481*min ((e-ℓ)*L) (2.81+max 0 (e-0.5)*L))
  rw [← sqrt_mul (zero_le_one.trans y1)]
  exact sqrt_le_sqrt (by nlinarith only [combined,y1])

theorem clip_scale {h a e : ℝ} (height : 1000 ≤ h)
    (area : a ≤ e*h) (small : e ≤ 0.5) :
    clipBound a h ≤ min 1 (9.38*dyad ((3/2 : ℝ)*(e-0.5)*1000)) := by
  unfold clipBound
  refine min_le_min le_rfl ?_
  have diff : (3/2 : ℝ)*(a-h/2) ≤ (3/2 : ℝ)*(e-0.5)*1000 := by
    nlinarith only [area,mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr height)]
  exact mul_le_mul clip_coefficient (dyad_order diff) (dyad_pos _).le (by norm_num)

/-- A common per-area quote now applies to one finite long deficit shell.
The support is the actual set of two-dimensional occupied boxes. -/
theorem sum_shell_diagonal (T : Finset Cell) {h r B top step growth : ℝ}
    {bins startLoss endLoss : ℕ} (wp : 0 < step) (bp : 0 < bins)
    (radius : 0.4949*dyad (h/2) ≤ r) (growth0 : 0 ≤ growth)
    (eta : Cell → ℝ) (li : ∀ k ∈ T, 0 < k.1) (eta0 : ∀ k ∈ T, 0 ≤ eta k)
    (support : ∀ k ∈ T, (k.1 : ℝ) ≤ B ∧ longLoss B k.1 ∈ Ico startLoss endLoss ∧
      top-(bins : ℝ)*step ≤ ((k.1+k.2 : ℕ) : ℝ) ∧ ((k.1+k.2 : ℕ) : ℝ) ≤ top)
    (i₀ : ℝ) (iLow : ∀ k ∈ T, i₀ ≤ (k.1 : ℝ))
    (price : ℕ → ℝ) (nn : 0 ≤ price) (anti : AntitoneOn price (Set.Iio bins))
    (estimate : ∀ k ∈ T, 2*eta k*clipBound ((k.1 : ℝ)+k.2) h*
      rootBound i₀ ((k.1 : ℝ)+k.2) h ≤ growth*price (MonotoneAreaSum.bucket top step bins (k.1+k.2))) :
    (∑ k ∈ T, eta k*diagonalFactor (2^k.1) (2^k.2) r) ≤
      0.161*ShiftedIdentityMoments.diagonalFactor 0.4949 h*sqrt (1/2 : ℝ)*dyad (B/2)*growth*
        ((∑ u ∈ Ico startLoss endLoss, dyad (-(u : ℝ)/2))*
          (step*(∑ i ∈ range bins,price i)+price 0)) := by
  let C := 0.161*ShiftedIdentityMoments.diagonalFactor 0.4949 h*sqrt (1/2 : ℝ)
  let w (k : Cell) := price (MonotoneAreaSum.bucket top step bins (k.1+k.2))
  have C0 : 0 ≤ C := by
    have hD := (dyad_pos (-h/4)).le
    unfold C ShiftedIdentityMoments.diagonalFactor
    positivity
  have charge (k : Cell) (hk : k ∈ T) :
      eta k*diagonalFactor (2^k.1) (2^k.2) r ≤ C*dyad (B/2)*growth*
        (dyad (((k.1 : ℝ)-B)/2)*w k) := by
    refine (D9CompleteDiagonal1077.point_area k (li k hk) radius (eta0 k hk) (iLow k hk)).trans ?_
    have fact : dyad ((k.1 : ℝ)/2) = dyad (B/2)*dyad (((k.1 : ℝ)-B)/2) := by
      rw [←dyad_add]
      congr 1
      ring
    have pos : 0 ≤ C*dyad ((k.1 : ℝ)/2) := mul_nonneg C0 (dyad_pos _).le
    have da := mul_le_mul_of_nonneg_left (estimate k hk) pos
    unfold C at da
    rw [fact] at da
    unfold C w
    rw [fact]
    convert da using 1 <;> ring
  calc
    _ ≤ ∑ k ∈ T, C*dyad (B/2)*growth*(dyad (((k.1 : ℝ)-B)/2)*w k) := sum_le_sum charge
    _ = C*dyad (B/2)*growth*(∑ k ∈ T,dyad (((k.1 : ℝ)-B)/2)*w k) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_shell_area T wp bp support price nn anti)
      (mul_nonneg (mul_nonneg C0 (dyad_pos _).le) growth0)

#print axioms mode_norm
#print axioms collision_scale
#print axioms clip_scale
#print axioms sum_shell_diagonal

end
end OppermannP2.NearShellPricing1000

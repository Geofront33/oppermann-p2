import TaperedMainIntegral1027
import ShiftedMainAt968

/-! Apply the common shifted main argument to the tapered marked cap.
On the part whose cap changes the upper-sieve correction is already zero,
so increasing the depth only decreases the shift sensitivity. -/
namespace OppermannP2.TaperedMain1027

open Finset Real LegendreP2 TentTailCount ScoreSieveShiftedMass
open EulerScoreLaw ScoreSieveLevels ScoreSieveFirstLayer
open ScoreSieveMarked (ordinaryHeight lastHeight grossHeight spatialHeight)
open ScoreSievePhysical (markedPrimes mem_markedPrimes harmonicAt)
open ScoreSieveShiftedHarmonic (maxShift sensitivity)
open ShiftedMainAt968 (weightAtDepth sensitivityAtDepth shifted_main_of_budgets_with)
open AdaptiveMarkedDepth (depth depthAt cap capAtSpatial depthAt_eq_low)
open TailHeight (height2 height2_log)

noncomputable section

private theorem old_depth_le_at {spatial : ℝ} (lower : 0.498 ≤ spatial) (t : ℝ) (hi : t ≤ lastHeight) :
    markedExponent t ≤ depthAt spatial t := by
  unfold markedExponent depthAt
  apply le_min (min_le_left _ _)
  apply le_min
  · exact (min_le_right _ _).trans (by norm_num; linarith only [lower])
  · exact (min_le_right _ _).trans (by linarith only [hi])

private theorem depth_min_at {spatial t : ℝ} (lower : 0.498 ≤ spatial) (hi : t ≤ lastHeight) :
    (0.01494:ℝ) ≤ depthAt spatial t := by
  unfold depthAt
  apply le_min
  · norm_num at hi ⊢
    linarith only [hi]
  · apply le_min <;> norm_num at hi ⊢ <;> linarith only [hi,lower]

private theorem sensitivity_le_at {spatial t : ℝ} (spatialLower : 0.498 ≤ spatial) (hi : t ≤ lastHeight) :
    sensitivityAtDepth (depthAt spatial) t ≤ sensitivity t := by
  by_cases lo : t ≤ 2/5
  · unfold sensitivityAtDepth sensitivity weightAtDepth
    rw [depthAt_eq_low spatialLower lo]
    exact le_rfl
  have oldLower : (0.01494:ℝ) ≤ markedExponent t := by
    unfold markedExponent
    apply le_min <;> norm_num at hi ⊢ <;> linarith only [hi]
  have order := old_depth_le_at spatialLower t hi
  have upper : depthAt spatial t ≤ grossHeight-t := min_le_left _ _
  have low : depthAt spatial t / ordinaryHeight ≤ 3 := by
    norm_num at upper lo ⊢
    linarith only [lo,upper]
  have lower : markedExponent t / ordinaryHeight ≤ 3 :=
    (div_le_div_of_nonneg_right order (by norm_num)).trans low
  have factor : 0 ≤ 1-ScoreSieveMarked.richert*t := by norm_num at hi ⊢; linarith only [hi]
  have oldPos : 0 < markedExponent t / ordinaryHeight :=
    div_pos (oldLower.trans_lt' (by norm_num)) (by norm_num)
  have oldShiftPos : 0 < markedExponent t-maxShift := by
    norm_num at oldLower ⊢
    linarith only [oldLower]
  unfold sensitivityAtDepth weightAtDepth sensitivity ScoreSieveMarked.weight ScoreSieveMarked.level
  change _ ≤ (1-ScoreSieveMarked.richert*t)*
    (1+(max 0 (markedExponent t/ordinaryHeight-3))^2/4) /
      (markedExponent t/ordinaryHeight)/(markedExponent t-maxShift)
  rw [max_eq_left (sub_nonpos.mpr low),max_eq_left (sub_nonpos.mpr lower)]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero,mul_one]
  apply (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left factor oldPos (div_le_div_of_nonneg_right order (by norm_num)))
    (oldShiftPos.le.trans (sub_le_sub_right order maxShift))).trans
  exact div_le_div_of_nonneg_left (div_nonneg factor oldPos.le) oldShiftPos
    (sub_le_sub_right order maxShift)

/-- The shift and the ordinary base price are common to both spatial caps.
Only the marked integral and the numerical log floor enter the bound. -/
theorem main_with_integral {n : ℕ} {spatial markMass target floor ρ : ℝ}
    (theta : DyadicPrimeMass.Theta4) (spatialLower : 0.498 ≤ spatial) (spatialUpper : spatial ≤ 0.499)
    (hL : 684 ≤ logReference n)
    (integral : TaperedMainIntegral1027.integralAt spatial+0.00000125 ≤ markMass)
    (depthBound : floor ≤ (0.01494-maxShift)*logReference n) (floorPos : delta < floor)
    (ratioPos : 0 < ρ) (ratioLe : ρ ≤ 1) (safe : ρ ≤ (1-delta/floor)*0.56/constant)
    (targetNonneg : 0 ≤ target)
    (budget : target < 3.562*(0.896*1.22714/ScoreSieveShiftedHarmonic.baseParameter-(markMass+1.028/2000)/ρ)) :
    target < triangularMean (shiftWidth (logReference n)) (fun s =>
      harmonicAt n (base (logReference n)-s) (fun p => capAtSpatial spatial (logReference n) p-s)) := by
  let L := logReference n
  have lp : 0 < L := by linarith only [hL]
  have h80 : 80 ≤ ordinaryHeight*L := by norm_num; linarith only [hL]
  have mass := TaperedMainIntegral1027.prime_mass_le_at theta spatialLower spatialUpper h80 (markedPrimes L)
    (fun p hp => let ⟨prime,lo,hi⟩ := mem_markedPrimes.mp hp; ⟨prime,lo,hi.le⟩)
  have marks : (∑ p ∈ markedPrimes L, sensitivityAtDepth (depthAt spatial) (log p/L)/p) ≤ 1.028 := by
    refine (sum_le_sum (fun p hp => div_le_div_of_nonneg_right
      (sensitivity_le_at spatialLower ?_) (Nat.cast_nonneg p))).trans
        (ShiftedMainSensitivity.marked_sensitivity_at_684 theta hL)
    obtain ⟨prime,_lo,hi⟩ := mem_markedPrimes.mp hp
    exact (div_le_iff₀ lp).mpr (by
      simpa only [log_exp] using log_le_log (Nat.cast_pos.mpr prime.pos) hi.le)
  exact shifted_main_of_budgets_with (depthAt spatial) (fun _ => depth_min_at spatialLower)
    (fun _ => min_le_left _ _) theta (by linarith only [hL]) depthBound floorPos ratioPos ratioLe safe
    (mass.trans integral) marks (by norm_num) targetNonneg budget

theorem main_on_ray {n : ℕ} (theta : DyadicPrimeMass.Theta4) (height : 1027 ≤ height2 n) :
    0.01646 < triangularMean (shiftWidth (logReference n)) (fun s =>
      harmonicAt n (base (logReference n)-s) (fun p => cap (logReference n) p-s)) := by
  have hL : 711 ≤ logReference n := by
    have h := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    rw [height2_log] at h
    linarith only [Real.log_two_gt_d9,h]
  have integral := TaperedMainIntegral1027.integral_lt
  change TaperedMainIntegral1027.integralAt 0.498 < 0.243218808 at integral
  exact main_with_integral (spatial:=0.498) (floor:=9.911) (ρ:=0.996391) (markMass:=0.2432201)
    theta le_rfl (by norm_num) (by linarith only [hL]) (by linarith only [integral])
    (by norm_num; linarith only [hL]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem main_on_ray_1000 {n : ℕ} (theta : DyadicPrimeMass.Theta4) (height : 1000 ≤ height2 n) :
    0.01659 < triangularMean (shiftWidth (logReference n)) (fun s =>
      harmonicAt n (base (logReference n)-s) (fun p => capAtSpatial 0.49895 (logReference n) p-s)) := by
  have hL : 693 ≤ logReference n := by
    have h := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    rw [height2_log] at h
    linarith only [Real.log_two_gt_d9,h]
  have integral := TaperedMainIntegral1027.integral_lt_1000
  exact main_with_integral (spatial:=0.49895) (floor:=9.66) (ρ:=0.996389) (markMass:=0.24318313)
    theta (by norm_num) (by norm_num) (by linarith only [hL]) (by linarith only [integral])
    (by norm_num; linarith only [hL]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem main_on_ray_988 {n : ℕ} (theta : DyadicPrimeMass.Theta4) (height : 988 ≤ height2 n) :
    0.01658 < triangularMean (shiftWidth (logReference n)) (fun s =>
      harmonicAt n (base (logReference n)-s) (fun p => capAtSpatial 0.49895 (logReference n) p-s)) := by
  have hL : 684 ≤ logReference n := by
    have h := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    rw [height2_log] at h
    linarith only [Real.log_two_gt_d9,h]
  have integral := TaperedMainIntegral1027.integral_lt_1000
  exact main_with_integral (spatial:=0.49895) (floor:=9.53) (ρ:=0.996388) (markMass:=0.24318313)
    theta (by norm_num) (by norm_num) hL (by linarith only [integral])
    (by norm_num; linarith only [hL]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

#print axioms main_on_ray_988
#print axioms main_on_ray_1000
#print axioms main_on_ray

end
end OppermannP2.TaperedMain1027

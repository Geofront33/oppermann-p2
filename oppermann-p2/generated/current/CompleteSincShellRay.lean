import CompleteSincShellPrices
import PositiveNarrowInverse
import ShiftedAddressesFromVolume
import Mathlib.Analysis.Real.Pi.Bounds

/-! The complete non-equal-frequency bound decays from one height.
Its positive term uses the long-fibre moment and the elementary odd
harmonic cap one half. The old low-long inverse budget is also priced
here with the same physical comparison multiplier. -/

namespace OppermannP2.CompleteSincShellRay

open Real
open PrefixCrossedMomentsAudit (dyad G)
open TentTailCount (logReference)
open TailHeight (height2 height2_log)
open ScoreSieveWordMasks (comparisonCost)
open private dyad_pos dyad_order G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound integer_dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

def budget (h : ℝ) : ℝ :=
  160*G (1/2)*dyad (-0.038*h) +
    140*G (5/4)*(0.1584*h+1)*dyad (-0.0625*h) +
    256*(h+1)^2*dyad (-0.2416*h)

def fee (n : ℕ) : ℝ :=
  1.644*HeadTailBoxKernel.tailFee 1 (comparisonCost (ShiftedAddresses.paddedSize n))

theorem tail_coefficient : (1024:ℝ)/(π^2*0.4949) ≤ 256 := by
  apply (div_le_iff₀ (by positivity)).2
  have square : (3.14:ℝ)^2 ≤ π^2 := pow_le_pow_left₀ (by norm_num) pi_gt_d2.le 2
  linarith only [square]

private theorem cost_nonneg (n : ℕ) : 0 ≤ comparisonCost (ShiftedAddresses.paddedSize n) := by
  have address : (1:ℝ) ≤ ShiftedAddresses.paddedSize n :=
    (by norm_num : (1:ℝ) ≤ 1000000).trans (le_max_left _ _)
  change 0 ≤ 1.02+0.32*log (ShiftedAddresses.paddedSize n)
  exact add_nonneg (by norm_num) (mul_nonneg (by norm_num) (log_nonneg address))

private theorem fee_nonneg (n : ℕ) : 0 ≤ fee n := by
  have j0 := cost_nonneg n
  change 0 ≤ 1.644*(comparisonCost (ShiftedAddresses.paddedSize n)*
    (2*comparisonCost (ShiftedAddresses.paddedSize n)+1)^2)
  positivity

private theorem fee_growth {n : ℕ} (height : 1077 ≤ height2 n) :
    fee n ≤ (1.644*5.441*11.882^2)*(height2 n/1077)^3 := by
  let y := height2 n/1077
  let J := comparisonCost (ShiftedAddresses.paddedSize n)
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ) < 1077)).2 height
  have j0 : 0 ≤ J := cost_nonneg n
  have jcap := ShiftedAddresses.padded_cost_growth (n:=n) (anchor:=1077*log 2)
    (by positivity) (by rw [←height2_log]; gcongr) (by linarith only [log_two_lt_d9])
  have divLog : logReference n/(1077*log 2)=y := by
    rw [←height2_log]
    unfold y
    field_simp [ne_of_gt (log_pos (by norm_num : (1:ℝ) < 2))]
  rw [divLog] at jcap
  change J ≤ 5.441*y at jcap
  have inner : 2*J+1 ≤ 11.882*y := by linarith only [jcap,y1]
  change 1.644*(J*(2*J+1)^2) ≤ _
  calc
    _ ≤ 1.644*((5.441*y)*(11.882*y)^2) := by gcongr
    _ = _ := by unfold y; ring

private theorem G_five_quarters : G (5/4) ≤ 2 := by
  have t : dyad (-(5/4:ℝ)) ≤ 1/2 :=
    (dyad_order (by norm_num : -(5/4:ℝ) ≤ -1)).trans_eq (by unfold dyad; rw [rpow_neg_one]; norm_num)
  unfold PrefixCrossedMomentsAudit.G
  have base : (1/2:ℝ) ≤ 1-dyad (-(5/4)) := by linarith only [t]
  exact (inv_anti₀ (by norm_num : (0:ℝ) < 1/2) base).trans_eq (by norm_num)

private theorem bounds {n : ℕ} (height : 1077 ≤ height2 n) :
    ((31/250:ℝ)/0.56)*logReference n*fee n*budget (height2 n) ≤ 0.00005460 ∧
    ((31/250:ℝ)/0.56)*logReference n*fee n*PositiveNarrowInverse.inverseBudget (height2 n) ≤
      0.000000025 := by
  let h := height2 n
  let y := h/1077
  let W : ℝ := (31/250)/0.56*746.52*(1.644*5.441*11.882^2)
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1077).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ) < 1077)).2 height
  have Vnorm : ((31/250:ℝ)/0.56)*logReference n*fee n ≤ W*y^4 := by
    have logCap : logReference n ≤ 746.52*y := by
      rw [←height2_log]
      change h*log 2 ≤ 746.52*y
      have q := mul_le_mul_of_nonneg_left log_two_lt_d9.le h0
      unfold y
      linarith only [q,h0]
    calc
      _ ≤ ((31/250:ℝ)/0.56)*(746.52*y)*((1.644*5.441*11.882^2)*y^3) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left logCap (by norm_num))
          (fee_growth height) (fee_nonneg n) (by positivity)
      _ = _ := by unfold W; ring
  have gp : G (1/2) ≤ 3.41422 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_half
  have gp0 := (G_pos (by norm_num : (0:ℝ) < 1/2)).le
  have gi0 := (G_pos (by norm_num : (0:ℝ) < 5/4)).le
  have count : 0.1584*h+1 ≤ 172*y := by unfold y at *; linarith only [h0,y1]
  have countT : h+1 ≤ 1078*y := by unfold y at *; linarith only [h0,y1]
  have price : budget h ≤
      160*3.41422*dyad (-0.038*h) +
      140*2*(172*y)*dyad (-0.0625*h) +
      256*(1078*y)^2*dyad (-0.2416*h) := by
    unfold budget
    have pd := (dyad_pos (-0.038*h)).le
    have di := (dyad_pos (-0.0625*h)).le
    have dt := (dyad_pos (-0.2416*h)).le
    have gf := G_five_quarters
    gcongr
  have budget0 : 0 ≤ budget h := by
    unfold budget
    have p := (dyad_pos (-0.038*h)).le
    have i := (dyad_pos (-0.0625*h)).le
    have t := (dyad_pos (-0.2416*h)).le
    positivity
  have low0 : 0 ≤ PositiveNarrowInverse.inverseBudget h := by
    unfold PositiveNarrowInverse.inverseBudget
    have p := (dyad_pos (-0.0479*h)).le
    have i := (dyad_pos (-0.075*h)).le
    positivity
  have anchor (d : ℕ) (rate : ℝ) (fast : (d:ℝ)/1077+log 2*rate ≤ 0) :
      y^d*dyad (rate*h) ≤ dyad (rate*1077) :=
    FeeWeightedInverse.anchored (by norm_num) height d fast
  have p := anchor 4 (-0.038) (by norm_num; linarith only [log_two_gt_d9])
  have i := anchor 5 (-0.0625) (by norm_num; linarith only [log_two_gt_d9])
  have t := anchor 6 (-0.2416) (by norm_num; linarith only [log_two_gt_d9])
  have l₁ := anchor 4 (-0.0479) (by norm_num; linarith only [log_two_gt_d9])
  have l₂ := anchor 5 (-0.075) (by norm_num; linarith only [log_two_gt_d9])
  have p0 : dyad (-0.038*1077) ≤ 4.787e-13 :=
    dyad_bound (-40.926) 4.787e-13 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have i0 : dyad (-0.0625*1077) ≤ 5.46e-21 :=
    dyad_bound (-67.3125) 5.46e-21 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t0 : dyad (-0.2416*1077) ≤ 6e-79 :=
    (integer_dyad_bound (n:=260) (by norm_num)).trans (by
      rw [show (260:ℕ)=4*65 by decide,pow_mul]
      norm_num)
  have l10 : dyad (-0.0479*1077) ≤ 2.954e-16 :=
    dyad_bound (-51.5883) 2.954e-16 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l20 : dyad (-0.075*1077) ≤ 5e-25 :=
    dyad_bound (-80.775) 5e-25 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨?_,?_⟩
  · change _*budget h ≤ _
    calc
      _ ≤ W*y^4*(160*3.41422*dyad (-0.038*h)+
          140*2*(172*y)*dyad (-0.0625*h)+256*(1078*y)^2*dyad (-0.2416*h)) :=
        mul_le_mul Vnorm price budget0 (by positivity)
      _ = W*(160*3.41422*(y^4*dyad (-0.038*h))+
          140*2*172*(y^5*dyad (-0.0625*h))+256*1078^2*(y^6*dyad (-0.2416*h))) := by ring
      _ ≤ W*(160*3.41422*4.787e-13+140*2*172*5.46e-21+256*1078^2*6e-79) := by
        have b₁ := p.trans p0
        have b₂ := i.trans i0
        have b₃ := t.trans t0
        gcongr
      _ ≤ _ := by unfold W; norm_num
  · change _*PositiveNarrowInverse.inverseBudget h ≤ _
    calc
      _ ≤ W*y^4*PositiveNarrowInverse.inverseBudget h :=
        mul_le_mul_of_nonneg_right Vnorm low0
      _ = W*(400*(y^4*dyad (-0.0479*h))+256*1077*(y^5*dyad (-0.075*h))) := by
        unfold PositiveNarrowInverse.inverseBudget
        rw [show h=1077*y by unfold y; ring]
        ring
      _ ≤ W*(400*2.954e-16+256*1077*5e-25) := by
        have b₁ := l₁.trans l10
        have b₂ := l₂.trans l20
        gcongr
      _ ≤ _ := by unfold W; norm_num

theorem normalized_high {n : ℕ} (height : 1077 ≤ height2 n) :
    ((31/250:ℝ)/0.56)*logReference n*fee n*budget (height2 n) ≤ 0.00005460 :=
  (bounds height).1

theorem normalized_low_inverse {n : ℕ} (height : 1077 ≤ height2 n) :
    ((31/250:ℝ)/0.56)*logReference n*fee n*PositiveNarrowInverse.inverseBudget (height2 n) ≤
      0.000000025 := (bounds height).2

#print axioms normalized_high
#print axioms normalized_low_inverse

end
end OppermannP2.CompleteSincShellRay

import CompleteComparisonPayment
import CompleteSincShellPayment

/-! Pay the two complete-kernel off-diagonal contributions on their
natural domains: only the positive term uses the lower long-coordinate
cut, while the inverse term and the truncation tails use the area cap. -/

namespace OppermannP2.CompleteSincUniformExtras988

open Finset Real
open LegendreP2.FullScore (Cell)
open TentTailCount (logReference)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad G)
open ScoreSieveWordMasks (comparisonCost)
open HeadTailBoxKernel (tailFee)
open CompleteSincShellPayment (positiveDyad inverseDyad tailDyad)
open CompleteSincShellRay (fee)
open private fee_nonneg G_five_quarters from CompleteSincShellRay
open CompleteComparisonPayment (fee_growth_at pay_with_log)
open private card_shell from CompleteSincShellPayment
open private dyad_add dyad_inv dyad_order from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_pos G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound integer_dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

def positiveBudget (h : ℝ) : ℝ :=
  80*log 2*G (1/2)*dyad (-0.038*h)

def inverseTailBudget (h : ℝ) : ℝ :=
  70*G (5/4)*(0.162*h+1)*dyad (-0.0625*h)+256*(h+1)^2*dyad (-0.238*h)

private theorem tail_each {h r : ℝ} (rad : 0.4949*dyad (h/2) ≤ r)
    (k : Cell) (area : (k.1:ℝ)+k.2 ≤ 0.55*h) (short : (k.2:ℝ) ≤ 0.162*h) :
    tailDyad h r k ≤ 256*dyad (-0.238*h) := by
  have r0 : 0 ≤ r := (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.4949) (dyad_pos (h/2)).le).trans rad
  have top : dyad (2*(k.1:ℝ)+3*(k.2:ℝ)) ≤ dyad (1.262*h) :=
    dyad_order (by linarith only [area,short])
  have den0 : 0 < π^2*(0.4949*dyad (h/2))*dyad h :=
    mul_pos (by have := dyad_pos (h/2); positivity) (dyad_pos h)
  have size : π^2*(0.4949*dyad (h/2))*dyad h ≤ π^2*r*dyad h :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rad (sq_nonneg π)) (dyad_pos _).le
  have pull : π^2*(0.4949*dyad (h/2))*dyad h = (π^2*0.4949)*dyad (h/2+h) := by
    rw [dyad_add]
    ring
  unfold tailDyad
  calc
    _ ≤ 1024*dyad (1.262*h)/(π^2*r*dyad h) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left top (by positivity)) (by
        have := dyad_pos h; positivity)
    _ ≤ 1024*dyad (1.262*h)/(π^2*(0.4949*dyad (h/2))*dyad h) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (dyad_pos _).le) den0 size
    _ = (1024/(π^2*0.4949))*dyad (-0.238*h) := by
      rw [pull]
      have exponent : dyad (1.262*h)/(dyad (h/2+h)) = dyad (-0.238*h) := by
        rw [div_eq_mul_inv,dyad_inv,←dyad_add]
        congr 1
        ring
      rw [←exponent]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right CompleteSincShellRay.tail_coefficient (dyad_pos _).le

private theorem inverse_moment (T : Finset Cell) {h : ℝ} (h0 : 0 ≤ h)
    (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    (short : ∀ k ∈ T, (k.2:ℝ) ≤ 0.162*h) :
    (∑ k ∈ T, dyad ((5/4:ℝ)*((k.1:ℝ)+k.2)-(3/4:ℝ)*h)) ≤
      dyad (-0.0625*h)*G (5/4)*(0.162*h+1) := by
  have bound := ImprovedInverseMoments.level_moment T (rho:=fun _ => 1) (a:=5/4)
    (by norm_num) (by positivity) area short (fun _ _ => le_rfl)
  simp only [one_mul] at bound
  have shift := mul_le_mul_of_nonneg_right bound (dyad_pos (-(3/4:ℝ)*h)).le
  rw [sum_mul] at shift
  have term (k : Cell) :
      dyad ((5/4:ℝ)*k.1+(5/4:ℝ)*k.2)*dyad (-(3/4:ℝ)*h) =
        dyad ((5/4:ℝ)*((k.1:ℝ)+k.2)-(3/4:ℝ)*h) := by
    rw [←dyad_add]
    congr 1
    ring
  simp_rw [term] at shift
  convert shift using 1
  rw [show (-0.0625:ℝ)*h=(5/4:ℝ)*(0.55*h)+(-(3/4:ℝ)*h) by ring,dyad_add]
  ring

private theorem normalized {n : ℕ} (height : 988 ≤ height2 n) :
    ((31/250:ℝ)/0.56)*logReference n*fee n*positiveBudget (height2 n) ≤ 0.000181 ∧
    ((31/250:ℝ)/0.56)*logReference n*fee n*inverseTailBudget (height2 n) ≤ 1.12e-9 := by
  let h := height2 n
  let y := h/988
  let W : ℝ := (31/250)/0.56*684.829415*(1.644*5.441*11.882^2)
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 988).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ) < 988)).2 height
  have Vnorm : ((31/250:ℝ)/0.56)*logReference n*fee n ≤ W*y^4 := by
    have logCap : logReference n ≤ 684.829415*y := by
      rw [←height2_log]
      change h*log 2 ≤ 684.829415*y
      have q := mul_le_mul_of_nonneg_left log_two_lt_d9.le h0
      unfold y
      linarith only [q,h0]
    calc
      _ ≤ ((31/250:ℝ)/0.56)*(684.829415*y)*((1.644*5.441*11.882^2)*y^3) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left logCap (by positivity))
          (fee_growth_at (anchor:=988) (by norm_num) (by norm_num) height) (fee_nonneg n) (by positivity)
      _ = _ := by unfold W; ring
  have gp : G (1/2) ≤ 3.41422 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_half
  have gp0 := (G_pos (by norm_num : (0:ℝ) < 1/2)).le
  have gi0 := (G_pos (by norm_num : (0:ℝ) < 5/4)).le
  have count : 0.162*h+1 ≤ 161.056*y := by unfold y at *; linarith only [h0,y1]
  have countT : h+1 ≤ 989*y := by unfold y at *; linarith only [h0,y1]
  have log0 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have pd := (dyad_pos (-0.038*h)).le
  have di := (dyad_pos (-0.0625*h)).le
  have dt := (dyad_pos (-0.238*h)).le
  have bp0 : 0 ≤ positiveBudget h := by unfold positiveBudget; positivity
  have bi0 : 0 ≤ inverseTailBudget h := by unfold inverseTailBudget; positivity
  have lp : 0 ≤ log 2 := log_nonneg (by norm_num)
  have lhi := Real.log_two_lt_d9.le
  have bp : positiveBudget h ≤ 80*0.6931471808*3.41422*dyad (-0.038*h) := by unfold positiveBudget; gcongr
  have bi : inverseTailBudget h ≤
      70*2*(161.056*y)*dyad (-0.0625*h)+256*(989*y)^2*dyad (-0.238*h) := by
    have gi := G_five_quarters
    unfold inverseTailBudget
    gcongr
  have anchor (d : ℕ) (rate : ℝ) (fast : (d:ℝ)/988+log 2*rate ≤ 0) :
      y^d*dyad (rate*h) ≤ dyad (rate*988) :=
    FeeWeightedInverse.anchored (by norm_num) height d fast
  have p := anchor 4 (-0.038) (by norm_num; linarith only [log_two_gt_d9])
  have i := anchor 5 (-0.0625) (by norm_num; linarith only [log_two_gt_d9])
  have t := anchor 6 (-0.238) (by norm_num; linarith only [log_two_gt_d9])
  have p0 : dyad (-0.038*988) ≤ 4.991e-12 :=
    dyad_bound (-37.544) 4.991e-12 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have i0 : dyad (-0.0625*988) ≤ 2.58e-19 :=
    dyad_bound (-61.75) 2.58e-19 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t0 : dyad (-0.238*988) ≤ 2e-71 :=
    (integer_dyad_bound (n:=235) (by norm_num)).trans (by
      rw [show (235:ℕ)=5*47 by decide,pow_mul]
      norm_num)
  refine ⟨?_,?_⟩
  · change _*positiveBudget h ≤ _
    calc
      _ ≤ W*y^4*(80*0.6931471808*3.41422*dyad (-0.038*h)) := mul_le_mul Vnorm bp bp0 (by positivity)
      _ = W*(80*0.6931471808*3.41422*(y^4*dyad (-0.038*h))) := by ring
      _ ≤ W*(80*0.6931471808*3.41422*4.991e-12) := by have b := p.trans p0; gcongr
      _ ≤ _ := by unfold W; norm_num
  · change _*inverseTailBudget h ≤ _
    calc
      _ ≤ W*y^4*(70*2*(161.056*y)*dyad (-0.0625*h)+256*(989*y)^2*dyad (-0.238*h)) :=
        mul_le_mul Vnorm bi bi0 (by positivity)
      _ = W*(70*2*161.056*(y^5*dyad (-0.0625*h))+256*989^2*(y^6*dyad (-0.238*h))) := by ring
      _ ≤ W*(70*2*161.056*2.58e-19+256*989^2*2e-71) := by
        have b₁ := i.trans i0
        have b₂ := t.trans t0
        gcongr
      _ ≤ _ := by unfold W; norm_num

private theorem positive_log {n : ℕ} (height : 988 ≤ height2 n) :
    0 < logReference n := by
  rw [←height2_log]
  exact mul_pos ((by norm_num : (0:ℝ) < 988).trans_le height) (log_pos (by norm_num))

theorem paid_positive {n : ℕ} {r V : ℝ} (height : 988 ≤ height2 n) (r0 : 0 ≤ r)
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (T : Finset Cell) (rho eta : Cell → ℝ) (rho0 : ∀ k ∈ T, 0 ≤ rho k)
    (rhoHalf : ∀ k ∈ T, rho k ≤ log 2/2) (etaCap : ∀ k ∈ T, eta k ≤ 0.822)
    (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*height2 n)
    (long : ∀ k ∈ T, 0.426*height2 n ≤ (k.1:ℝ)) :
    tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))*r*
      (∑ k ∈ T, eta k*160*rho k*positiveDyad (height2 n) k) ≤ 0.000181*(r*V) := by
  let h := height2 n
  have log0 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have d := (dyad_pos (-0.038*h)).le
  have g := (G_pos (by norm_num : (0:ℝ) < 1/2)).le
  apply pay_with_log (positive_log height) r0 (B:=positiveBudget h) (by unfold positiveBudget; positivity) volume
    _ (normalized height).1
  have each (k : Cell) (hk : k ∈ T) :
      eta k*160*rho k*positiveDyad h k ≤ (1.644*40*log 2)*positiveDyad h k := by
    have p0 : 0 ≤ positiveDyad h k := (dyad_pos _).le
    calc
      _ ≤ 0.822*160*(log 2/2)*positiveDyad h k := by
        have a := etaCap k hk
        have b := rhoHalf k hk
        have c := rho0 k hk
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right a (by norm_num)) b c (by norm_num)) p0
      _ = _ := by ring
  have p := CompleteSincShellPrices.positive_long_moment T (rho:=fun _ => 1) area long (fun _ _ => le_rfl)
  simp only [one_mul] at p
  change (∑ k ∈ T, positiveDyad h k) ≤ _ at p
  calc
    _ ≤ ∑ k ∈ T, (1.644*40*log 2)*positiveDyad h k := sum_le_sum each
    _ ≤ (1.644*40*log 2)*(dyad (-0.038*h)*2*G (1/2)) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left p (by positivity)
    _ = _ := by unfold positiveBudget; ring

theorem paid_inverse_tail {n : ℕ} {r V : ℝ} (height : 988 ≤ height2 n)
    (radius : 0.4949*dyad (height2 n/2) ≤ r)
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (T : Finset Cell) (eta : Cell → ℝ) (etaCap : ∀ k ∈ T, eta k ≤ 0.822)
    (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*height2 n)
    (short : ∀ k ∈ T, (k.2:ℝ) ≤ 0.162*height2 n) :
    tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))*r*
      (∑ k ∈ T, (eta k*140*inverseDyad (height2 n) k+tailDyad (height2 n) r k)) ≤ 1.12e-9*(r*V) := by
  let h := height2 n
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 988).trans height
  have r0 : 0 ≤ r := (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.4949) (dyad_pos (h/2)).le).trans radius
  have d := (dyad_pos (-0.0625*h)).le
  have t0 := (dyad_pos (-0.238*h)).le
  have g := (G_pos (by norm_num : (0:ℝ) < 5/4)).le
  apply pay_with_log (positive_log height) r0 (B:=inverseTailBudget h) (by unfold inverseTailBudget; positivity) volume
    _ (normalized height).2
  have i := inverse_moment T h0 area short
  change (∑ k ∈ T, inverseDyad h k) ≤ _ at i
  have t := mul_le_mul_of_nonneg_right (card_shell T h0 area) (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) t0)
  have each (k : Cell) (hk : k ∈ T) :
      eta k*140*inverseDyad h k+tailDyad h r k ≤ (1.644*70)*inverseDyad h k+256*dyad (-0.238*h) := by
    have p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (etaCap k hk) (by norm_num : (0:ℝ) ≤ 140))
      (show 0 ≤ inverseDyad h k from (dyad_pos _).le)
    exact add_le_add (p.trans_eq (by ring)) (tail_each radius k (area k hk) (short k hk))
  calc
    _ ≤ ∑ k ∈ T, ((1.644*70)*inverseDyad h k+256*dyad (-0.238*h)) := sum_le_sum each
    _ ≤ (1.644*70)*(dyad (-0.0625*h)*G (5/4)*(0.162*h+1))+(h+1)^2*(256*dyad (-0.238*h)) := by
      simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left i (by norm_num)) (by linarith only [t])
    _ ≤ _ := by
      unfold inverseTailBudget
      have u := mul_nonneg (sq_nonneg (h+1)) t0
      nlinarith only [u]

#print axioms paid_positive
#print axioms paid_inverse_tail

end
end OppermannP2.CompleteSincUniformExtras988

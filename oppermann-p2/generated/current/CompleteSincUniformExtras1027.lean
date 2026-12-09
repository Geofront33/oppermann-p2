import CompleteSincUniformExtras
import D9CompleteDiagonal1027

/-! Pay the two complete-kernel off-diagonal contributions on their
natural domains: only the positive term uses the lower long-coordinate
cut, while the inverse term and the truncation tails use the area cap. -/

namespace OppermannP2.CompleteSincUniformExtras1027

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
open D9CompleteDiagonal1027 (fee_growth)
open CompleteSincUniformExtras (positiveBudget inverseTailBudget)
open private card_shell tail_each from CompleteSincShellPayment
open private dyad_pos G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private dyad_bound integer_dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

private theorem normalized {n : ℕ} (height : 1027 ≤ height2 n) :
    ((31/250:ℝ)/0.56)*logReference n*fee n*positiveBudget (height2 n) ≤ 0.00009714 ∧
    ((31/250:ℝ)/0.56)*logReference n*fee n*inverseTailBudget (height2 n) ≤ 2.18e-10 := by
  let h := height2 n
  let y := h/1027
  let W : ℝ := (31/250)/0.56*711.86216*(1.644*5.441*11.882^2)
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1027).trans height
  have y0 : 0 ≤ y := by unfold y; positivity
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ) < 1027)).2 height
  have Vnorm : ((31/250:ℝ)/0.56)*logReference n*fee n ≤ W*y^4 := by
    have logCap : logReference n ≤ 711.86216*y := by
      rw [←height2_log]
      change h*log 2 ≤ 711.86216*y
      have q := mul_le_mul_of_nonneg_left log_two_lt_d9.le h0
      unfold y
      linarith only [q,h0]
    calc
      _ ≤ ((31/250:ℝ)/0.56)*(711.86216*y)*((1.644*5.441*11.882^2)*y^3) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left logCap (by norm_num))
          (fee_growth height) (fee_nonneg n) (by positivity)
      _ = _ := by unfold W; ring
  have gp : G (1/2) ≤ 3.41422 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_half
  have gp0 := (G_pos (by norm_num : (0:ℝ) < 1/2)).le
  have gi0 := (G_pos (by norm_num : (0:ℝ) < 5/4)).le
  have count : 0.1584*h+1 ≤ 163.6768*y := by unfold y at *; linarith only [h0,y1]
  have countT : h+1 ≤ 1028*y := by unfold y at *; linarith only [h0,y1]
  have pd := (dyad_pos (-0.038*h)).le
  have di := (dyad_pos (-0.0625*h)).le
  have dt := (dyad_pos (-0.2416*h)).le
  have bp0 : 0 ≤ positiveBudget h := by unfold positiveBudget; positivity
  have bi0 : 0 ≤ inverseTailBudget h := by unfold inverseTailBudget; positivity
  have bp : positiveBudget h ≤ 80*3.41422*dyad (-0.038*h) := by unfold positiveBudget; gcongr
  have bi : inverseTailBudget h ≤
      70*2*(163.6768*y)*dyad (-0.0625*h)+256*(1028*y)^2*dyad (-0.2416*h) := by
    have gi := G_five_quarters
    unfold inverseTailBudget
    gcongr
  have anchor (d : ℕ) (rate : ℝ) (fast : (d:ℝ)/1027+log 2*rate ≤ 0) :
      y^d*dyad (rate*h) ≤ dyad (rate*1027) :=
    FeeWeightedInverse.anchored (by norm_num) height d fast
  have p := anchor 4 (-0.038) (by norm_num; linarith only [log_two_gt_d9])
  have i := anchor 5 (-0.0625) (by norm_num; linarith only [log_two_gt_d9])
  have t := anchor 6 (-0.2416) (by norm_num; linarith only [log_two_gt_d9])
  have p0 : dyad (-0.038*1027) ≤ 1.78655e-12 :=
    dyad_bound (-39.026) 1.78655e-12 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have i0 : dyad (-0.0625*1027) ≤ 4.761e-20 :=
    dyad_bound (-64.1875) 4.761e-20 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t0 : dyad (-0.2416*1027) ≤ 3e-75 :=
    (integer_dyad_bound (n:=248) (by norm_num)).trans (by
      rw [show (248:ℕ)=4*62 by decide,pow_mul]
      norm_num)
  refine ⟨?_,?_⟩
  · change _*positiveBudget h ≤ _
    calc
      _ ≤ W*y^4*(80*3.41422*dyad (-0.038*h)) := mul_le_mul Vnorm bp bp0 (by positivity)
      _ = W*(80*3.41422*(y^4*dyad (-0.038*h))) := by ring
      _ ≤ W*(80*3.41422*1.78655e-12) := by have b := p.trans p0; gcongr
      _ ≤ _ := by unfold W; norm_num
  · change _*inverseTailBudget h ≤ _
    calc
      _ ≤ W*y^4*(70*2*(163.6768*y)*dyad (-0.0625*h)+256*(1028*y)^2*dyad (-0.2416*h)) :=
        mul_le_mul Vnorm bi bi0 (by positivity)
      _ = W*(70*2*163.6768*(y^5*dyad (-0.0625*h))+256*1028^2*(y^6*dyad (-0.2416*h))) := by ring
      _ ≤ W*(70*2*163.6768*4.761e-20+256*1028^2*3e-75) := by
        have b₁ := i.trans i0
        have b₂ := t.trans t0
        gcongr
      _ ≤ _ := by unfold W; norm_num

private theorem pay_with {n : ℕ} {r V B P c : ℝ} (height : 1027 ≤ height2 n)
    (r0 : 0 ≤ r) (B0 : 0 ≤ B) (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (sumBound : P ≤ 1.644*B)
    (credit : ((31/250:ℝ)/0.56)*logReference n*fee n*B ≤ c) :
    tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))*r*P ≤ c*(r*V) := by
  let J := tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))
  have Lp : 0 < logReference n := by
    rw [←height2_log]
    exact mul_pos ((by norm_num : (0:ℝ)<1027).trans_le height) (log_pos (by norm_num))
  have V0 : 0 ≤ V := (pos_of_mul_pos_left ((by norm_num : (0:ℝ)<0.56).trans_le volume) (by positivity)).le
  have Jread : 1.644*J = fee n := by
    unfold J fee ShiftedAddresses.paddedSize ShiftedTailTransport.comparisonAddressSize
    rw [max_comm]
  have J0 : 0 ≤ J := by
    have b := fee_nonneg n
    rw [←Jread] at b
    linarith only [b]
  have fit : 1 ≤ V*(((31/250:ℝ)/0.56)*logReference n) := by linarith only [volume]
  calc
    _ ≤ (J*r)*(1.644*B) := mul_le_mul_of_nonneg_left sumBound (mul_nonneg J0 r0)
    _ = r*fee n*B := by rw [←Jread]; ring
    _ ≤ (r*fee n*B)*(V*(((31/250:ℝ)/0.56)*logReference n)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left fit (mul_nonneg (mul_nonneg r0 (fee_nonneg n)) B0)
    _ = (((31/250:ℝ)/0.56)*logReference n*fee n*B)*(r*V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right credit (mul_nonneg r0 V0)

theorem paid_positive {n : ℕ} {r V : ℝ} (height : 1027 ≤ height2 n) (r0 : 0 ≤ r)
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (T : Finset Cell) (rho eta : Cell → ℝ) (rho0 : ∀ k ∈ T, 0 ≤ rho k)
    (rhoHalf : ∀ k ∈ T, rho k ≤ 1/2) (etaCap : ∀ k ∈ T, eta k ≤ 0.822)
    (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*height2 n)
    (long : ∀ k ∈ T, 0.426*height2 n ≤ (k.1:ℝ)) :
    tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))*r*
      (∑ k ∈ T, eta k*160*rho k*positiveDyad (height2 n) k) ≤ 0.00009714*(r*V) := by
  let h := height2 n
  have d := (dyad_pos (-0.038*h)).le
  have g := (G_pos (by norm_num : (0:ℝ) < 1/2)).le
  apply pay_with height r0 (B:=positiveBudget h) (by unfold positiveBudget; positivity) volume
    _ (normalized height).1
  have each (k : Cell) (hk : k ∈ T) :
      eta k*160*rho k*positiveDyad h k ≤ (1.644*40)*positiveDyad h k := by
    have p0 : 0 ≤ positiveDyad h k := (dyad_pos _).le
    calc
      _ ≤ 0.822*160*(1/2)*positiveDyad h k := by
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
    _ ≤ ∑ k ∈ T, (1.644*40)*positiveDyad h k := sum_le_sum each
    _ ≤ (1.644*40)*(dyad (-0.038*h)*2*G (1/2)) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left p (by norm_num)
    _ = _ := by unfold positiveBudget; ring

theorem paid_inverse_tail {n : ℕ} {r V : ℝ} (height : 1027 ≤ height2 n)
    (radius : 0.4949*dyad (height2 n/2) ≤ r)
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (T : Finset Cell) (eta : Cell → ℝ) (etaCap : ∀ k ∈ T, eta k ≤ 0.822)
    (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*height2 n)
    (short : ∀ k ∈ T, (k.2:ℝ) ≤ 0.1584*height2 n) :
    tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))*r*
      (∑ k ∈ T, (eta k*140*inverseDyad (height2 n) k+tailDyad (height2 n) r k)) ≤ 2.18e-10*(r*V) := by
  let h := height2 n
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1027).trans height
  have r0 : 0 ≤ r := (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.4949) (dyad_pos (h/2)).le).trans radius
  have d := (dyad_pos (-0.0625*h)).le
  have t0 := (dyad_pos (-0.2416*h)).le
  have g := (G_pos (by norm_num : (0:ℝ) < 5/4)).le
  apply pay_with height r0 (B:=inverseTailBudget h) (by unfold inverseTailBudget; positivity) volume
    _ (normalized height).2
  have i := CompleteSincShellPrices.inverse_moment T h0 area short
  change (∑ k ∈ T, inverseDyad h k) ≤ _ at i
  have t := mul_le_mul_of_nonneg_right (card_shell T h0 area) (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) t0)
  have each (k : Cell) (hk : k ∈ T) :
      eta k*140*inverseDyad h k+tailDyad h r k ≤ (1.644*70)*inverseDyad h k+256*dyad (-0.2416*h) := by
    have p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (etaCap k hk) (by norm_num : (0:ℝ) ≤ 140))
      (show 0 ≤ inverseDyad h k from (dyad_pos _).le)
    exact add_le_add (p.trans_eq (by ring)) (tail_each radius k (area k hk) (short k hk))
  calc
    _ ≤ ∑ k ∈ T, ((1.644*70)*inverseDyad h k+256*dyad (-0.2416*h)) := sum_le_sum each
    _ ≤ (1.644*70)*(dyad (-0.0625*h)*G (5/4)*(0.1584*h+1))+(h+1)^2*(256*dyad (-0.2416*h)) := by
      simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left i (by norm_num)) (by linarith only [t])
    _ ≤ _ := by
      unfold inverseTailBudget
      have u := mul_nonneg (sq_nonneg (h+1)) t0
      nlinarith only [u]

#print axioms paid_positive
#print axioms paid_inverse_tail

end
end OppermannP2.CompleteSincUniformExtras1027

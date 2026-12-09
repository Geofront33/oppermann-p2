import ImprovedIdentityInverse
import TailHeight
import OppermannP2.Analytic.HeadTail.HeadTailWindowRectangleAudit
import OppermannP2.Analytic.HeadTail.PrefixCrossedConstantsAudit
import OppermannP2.Analytic.ScoreSieveShellEnvelope
import Batteries.Tactic.OpenPrivate

/-! Sum the two new inverse weights by physical short-axis fibres. The
first uses a geometric series on both axes. The second uses one short
coordinate count and never needs the prime-pair density estimate. -/

namespace OppermannP2.ImprovedInverseMoments

open Finset Real LegendreP2
open TentTailCount (logReference reference)
open LegendreP2.FullScore (Cell)
open PrefixCrossedMomentsAudit (dyad)
open HeadTailWindowMoment (mixed_from_short)
open private dyad_add dyad_pos dyad_order dyad_inv dyad_rpow cast_axis pow_dyad G_pos
  from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private geometric_from_top from OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit
open TailHeight (height2 height2_log)

noncomputable section

/-- The rectangular moment with strictly greater short than long exponent. -/
theorem mixed_moment (T : Finset Cell) {rho : Cell → ℝ} {a t A B : ℝ}
    (ap : 0 < a) (tp : 0 < t) (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ A)
    (short : ∀ k ∈ T, (k.2:ℝ) ≤ B) (unit : ∀ k ∈ T, rho k ≤ 1) :
    (∑ k ∈ T, rho k*dyad (a*k.1+(a+t)*k.2)) ≤ dyad (a*A+t*B)*PrefixCrossedMomentsAudit.G a*PrefixCrossedMomentsAudit.G t := by
  refine mixed_from_short T (profile := fun _ => 1) ap area unit (fun _ _ => zero_le_one) ?_
  simpa only [one_mul,dyad,Real.rpow_zero,mul_one] using
    (show (∑ j ∈ T.image Prod.snd, dyad (-t*(B-j))) ≤ PrefixCrossedMomentsAudit.G t from by
      have read (j : ℕ) : dyad (-t*(B-j)) = dyad (t*j+(-t*B)) := by congr 1; ring
      simp_rw [read]
      refine (geometric_from_top (T.image Prod.snd) (v := 0) tp ?_).trans_eq ?_
      · intro j hj
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
        have jle := mul_le_mul_of_nonneg_left (short k hk) tp.le
        linarith only [jle]
      · simp [dyad])

/-- Equal exponents still pay the long geometric factor. The short
coordinate needs one term per integer up to its upper endpoint. -/
theorem level_moment (T : Finset Cell) {rho : Cell → ℝ} {a A B : ℝ}
    (ap : 0 < a) (B0 : 0 ≤ B) (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ A)
    (short : ∀ k ∈ T, (k.2:ℝ) ≤ B) (unit : ∀ k ∈ T, rho k ≤ 1) :
    (∑ k ∈ T, rho k*dyad (a*k.1+a*k.2)) ≤ dyad (a*A)*PrefixCrossedMomentsAudit.G a*(B+1) := by
  have inside : T.image Prod.snd ⊆ range (⌊B⌋₊+1) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (short k hk)))
  have card : (T.image Prod.snd).card ≤ ⌊B⌋₊+1 := (card_le_card inside).trans_eq (card_range _)
  have exactCard : ((T.image Prod.snd).card:ℝ) ≤ B+1 :=
    (by exact_mod_cast card : ((T.image Prod.snd).card:ℝ) ≤ (⌊B⌋₊:ℝ)+1).trans
      (add_le_add (Nat.floor_le B0) le_rfl)
  have out := mixed_from_short T (profile := fun _ => 1) (t := 0) (B := B) (C := B+1)
    ap area unit (fun _ _ => zero_le_one)
    (by simpa [dyad] using exactCard)
  simpa only [add_zero,zero_mul] using out

def halfBudget (lam h : ℝ) : ℝ :=
  (2*sqrt 2*6.27/lam^(1/2:ℝ))*PrefixCrossedMomentsAudit.G (3/4)*PrefixCrossedMomentsAudit.G (1/4)*dyad (-0.0484625*h)

def threeQuartersBudget (lam h : ℝ) : ℝ :=
  (4*15.2/lam^(3/4:ℝ))*PrefixCrossedMomentsAudit.G 1*(0.15615*h+1)*dyad (-0.075*h)

def inverseBudget (lam h : ℝ) : ℝ :=
  (h*log 2)*(halfBudget lam h+threeQuartersBudget lam h)

private theorem axis_scaling (k : Cell) {a b c h : ℝ} :
    ((2^k.1:ℕ):ℝ)^a*((2^k.2:ℕ):ℝ)^b/(dyad h)^c =
      dyad (a*k.1+b*k.2-c*h) := by
  rw [cast_axis,cast_axis,dyad_rpow,dyad_rpow,dyad_rpow,div_eq_mul_inv,dyad_inv,
    ← dyad_add,← dyad_add]
  congr 1
  ring

/-- The two inverse terms summed over any actual subset of a physical
occupied rectangle footprint. The area and short-coordinate caps can
come from any construction of that footprint. -/
theorem normalized_sum (T : Finset Cell) {rho : Cell → ℝ} {h r lam : ℝ}
    (h0 : 0 ≤ h) (lam0 : 0 < lam) (rad : lam*dyad (h/2) ≤ r)
    (rho0 : ∀ k ∈ T, 0 ≤ rho k) (unit : ∀ k ∈ T, rho k ≤ 1)
    (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    (short : ∀ k ∈ T, (k.2:ℝ) ≤ 0.15615*h) :
    (∑ k ∈ T, ImprovedIdentityInverse.normalizedPrice (2^k.1) (2^k.2) (dyad h) r (rho k)) ≤
      halfBudget lam h+threeQuartersBudget lam h := by
  let c₁ := (2*sqrt 2*6.27)/lam^(1/2:ℝ)
  let c₂ := (4*15.2:ℝ)/lam^(3/4:ℝ)
  have c₁0 : 0 ≤ c₁ := by unfold c₁; positivity
  have c₂0 : 0 ≤ c₂ := by unfold c₂; positivity
  have radius : lam*sqrt (dyad h) ≤ r := by
    rw [sqrt_eq_rpow,dyad_rpow,show h*(1/2:ℝ) = h/2 by ring]
    exact rad
  have p (k : Cell) (hk : k ∈ T) :
      ImprovedIdentityInverse.normalizedPrice (2^k.1) (2^k.2) (dyad h) r (rho k) ≤
        (c₁*dyad (-h/2))*(rho k*dyad ((3/4:ℝ)*k.1+k.2)) +
        (c₂*dyad (-(5/8:ℝ)*h))*(rho k*dyad ((k.1:ℝ)+k.2)) := by
    have bound := ImprovedIdentityInverse.normalized_price_le (2^k.1) (2^k.2)
      (by positivity) (by positivity) (dyad_pos _) lam0 (rho0 k hk) radius
    have axisOne := axis_scaling k (a:=3/4) (b:=1) (c:=1/2) (h:=h)
    have axisTwo := axis_scaling k (a:=1) (b:=1) (c:=5/8) (h:=h)
    rw [rpow_one,one_mul] at axisOne
    rw [rpow_one,rpow_one,one_mul,one_mul] at axisTwo
    apply bound.trans_eq
    unfold c₁ c₂
    calc
      _ = (2*sqrt 2*6.27/lam^(1/2:ℝ))*rho k*
          (((2^k.1:ℕ):ℝ)^(3/4:ℝ)*((2^k.2:ℕ):ℝ)/(dyad h)^(1/2:ℝ)) +
        (4*15.2/lam^(3/4:ℝ))*rho k*
          (((2^k.1:ℕ):ℝ)*((2^k.2:ℕ):ℝ)/(dyad h)^(5/8:ℝ)) := by ring
      _ = _ := by
        rw [axisOne,axisTwo]
        simp_rw [sub_eq_add_neg,dyad_add]
        rw [show -((1/2:ℝ)*h) = -h/2 by ring,show -((5/8:ℝ)*h) = -(5/8:ℝ)*h by ring]
        ring
  have first := mixed_moment T (a:=3/4) (t:=1/4) (by norm_num) (by norm_num) area short unit
  have second := level_moment T (a:=1) (by norm_num) (by positivity) area short unit
  rw [show (3/4+1/4:ℝ)=1 by norm_num] at first
  simp only [one_mul] at first second
  calc
    _ ≤ ∑ k ∈ T, ((c₁*dyad (-h/2))*(rho k*dyad ((3/4:ℝ)*k.1+k.2)) +
        (c₂*dyad (-(5/8:ℝ)*h))*(rho k*dyad ((k.1:ℝ)+k.2))) := sum_le_sum p
    _ ≤ (c₁*dyad (-h/2))*(dyad ((3/4:ℝ)*(0.55*h)+(1/4:ℝ)*(0.15615*h))*PrefixCrossedMomentsAudit.G (3/4)*PrefixCrossedMomentsAudit.G (1/4)) +
        (c₂*dyad (-(5/8:ℝ)*h))*(dyad (0.55*h)*PrefixCrossedMomentsAudit.G 1*(0.15615*h+1)) := by
      simp only [sum_add_distrib,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left first (mul_nonneg c₁0 (dyad_pos _).le))
        (mul_le_mul_of_nonneg_left second (mul_nonneg c₂0 (dyad_pos _).le))
    _ = _ := by
      unfold halfBudget threeQuartersBudget c₁ c₂
      have eq₁ : dyad (-0.0484625*h) =
          dyad (-h/2)*dyad ((3/4:ℝ)*(0.55*h)+(1/4:ℝ)*(0.15615*h)) := by rw [← dyad_add]; congr 1; ring
      have eq₂ : dyad (-0.075*h) = dyad (-(5/8:ℝ)*h)*dyad (0.55*h) := by rw [← dyad_add]; congr 1; ring
      rw [eq₁,eq₂]
      ring

private theorem linear_ray {h d : ℝ} (height : 1398 ≤ h) (fast : 1 ≤ (d*log 2)*1398) :
    h*dyad (-d*h) ≤ 1398*dyad (-d*1398) := by
  have bound := ScoreSieveShellEnvelope.linear_decay_at (decay := d*log 2)
    (by norm_num : (0:ℝ) < 1398) height fast
  unfold dyad
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2),rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  rwa [show log (2:ℝ)*(-d*h) = -(d*log 2)*h by ring,
    show log (2:ℝ)*(-d*1398) = -(d*log 2)*1398 by ring]

private theorem quadratic_ray {h d : ℝ} (height : 1398 ≤ h) (fast : 1 ≤ ((d/2)*log 2)*1398) :
    h^2*dyad (-d*h) ≤ (1398:ℝ)^2*dyad (-d*1398) := by
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1398).trans height
  have expo := linear_ray (d:=d/2) height fast
  have square := pow_le_pow_left₀ (mul_nonneg h0 (dyad_pos _).le) expo 2
  rw [mul_pow,mul_pow,pow_dyad,pow_dyad] at square
  change h^2*dyad (-(d/2)*h*(2:ℝ)) ≤ (1398:ℝ)^2*dyad (-(d/2)*1398*(2:ℝ)) at square
  rwa [show -(d/2)*h*2 = -d*h by ring,show -(d/2)*1398*2 = -d*1398 by ring] at square

private theorem G_threeQuarters_le : PrefixCrossedMomentsAudit.G (3/4) ≤ 4 := by
  have pos : 0 < 1-dyad (-(1/2)) := by
    unfold dyad
    have lt := rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (by norm_num : (-(1/2):ℝ) < 0)
    simpa only [rpow_zero, sub_pos] using lt
  have compare : PrefixCrossedMomentsAudit.G (3/4) ≤ PrefixCrossedMomentsAudit.G (1/2) := by
    unfold PrefixCrossedMomentsAudit.G
    exact inv_anti₀ pos (sub_le_sub_left (dyad_order (by norm_num)) 1)
  have start : PrefixCrossedMomentsAudit.G (1/2) ≤ 3.41422 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_half
  exact compare.trans (start.trans (by norm_num))

private theorem G_quarter_le : PrefixCrossedMomentsAudit.G (1/4) ≤ 8 := by
  have start : PrefixCrossedMomentsAudit.G (1/4) ≤ 6.2853 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using PrefixCrossedConstantsAudit.geometric_quarter
  exact start.trans (by norm_num)

private theorem G_one : PrefixCrossedMomentsAudit.G 1 = 2 := by
  unfold PrefixCrossedMomentsAudit.G dyad
  rw [rpow_neg_one]
  norm_num

private theorem half_coefficient_le :
    (2*sqrt 2*6.27/(0.4949:ℝ)^(1/2:ℝ)) ≤ 30 := by
  rw [← sqrt_eq_rpow]
  have hi : sqrt (2:ℝ) ≤ 1.5 := (sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  have lo : (0.7:ℝ) ≤ sqrt 0.4949 := (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hi,lo]

private theorem threeQuarters_coefficient_le :
    (4*15.2/(0.4949:ℝ)^(3/4:ℝ)) ≤ 128 := by
  have lo : (0.4949:ℝ) ≤ (0.4949:ℝ)^(3/4:ℝ) := by
    simpa using rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 0.4949)
      (by norm_num : (0.4949:ℝ) ≤ 1) (by norm_num : (3/4:ℝ) ≤ 1)
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [lo]

/-- One ray budget for the improved identity inverse part in units of
the physical radius divided by the natural-log height. -/
theorem inverse_budget_ray {h : ℝ} (height : 1398 ≤ h) :
    inverseBudget 0.4949 h ≤ 0.000000000001 := by
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1398).trans height
  have L0 : 0 ≤ h*log 2 := by positivity
  have Lh : h*log 2 ≤ h := by
    have edge : log (2:ℝ) ≤ 1 := by linarith only [log_two_lt_d9]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left edge h0
  have h₁ : halfBudget 0.4949 h ≤ 960*dyad (-0.0484625*h) := by
    have g0 := (G_pos (by norm_num : (0:ℝ) < 3/4)).le
    have g1 := (G_pos (by norm_num : (0:ℝ) < 1/4)).le
    unfold halfBudget
    refine mul_le_mul_of_nonneg_right ?_ (dyad_pos _).le
    exact (mul_le_mul (mul_le_mul half_coefficient_le G_threeQuarters_le g0 (by norm_num))
      G_quarter_le g1 (by norm_num)).trans (by norm_num)
  have h₂ : threeQuartersBudget 0.4949 h ≤ 256*h*dyad (-0.075*h) := by
    have q : (0.15615:ℝ)*h+1 ≤ h := by linarith only [height]
    unfold threeQuartersBudget
    rw [G_one]
    have coef : (4*15.2/(0.4949:ℝ)^(3/4:ℝ))*2 ≤ 256 :=
      (mul_le_mul_of_nonneg_right threeQuarters_coefficient_le (by norm_num : (0:ℝ) ≤ 2)).trans
        (by norm_num)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul coef q (by positivity : 0 ≤ (0.15615:ℝ)*h+1) (by norm_num)) (dyad_pos _).le
  have lin := linear_ray (d:=0.0484625) height (by linarith only [log_two_gt_d9])
  have quad := quadratic_ray (d:=0.075) height (by linarith only [log_two_gt_d9])
  have firstAnchor : dyad (-0.0484625*1398) ≤ 1/(2:ℝ)^67 := by
    refine (dyad_order (show -0.0484625*1398 ≤ -(67:ℝ) by norm_num)).trans_eq ?_
    unfold dyad
    rw [rpow_neg (by norm_num),one_div]
    congr 1
    simpa only [Nat.cast_ofNat] using (rpow_natCast (2:ℝ) 67)
  have secondAnchor : dyad (-0.075*1398) ≤ 1/(2:ℝ)^104 := by
    refine (dyad_order (show -0.075*1398 ≤ -(104:ℝ) by norm_num)).trans_eq ?_
    unfold dyad
    rw [rpow_neg (by norm_num),one_div]
    congr 1
    simpa only [Nat.cast_ofNat] using (rpow_natCast (2:ℝ) 104)
  have G₁ := G_pos (by norm_num : (0:ℝ) < 3/4)
  have G₂ := G_pos (by norm_num : (0:ℝ) < 1/4)
  have G₃ := G_pos (by norm_num : (0:ℝ) < 1)
  have budget0 : 0 ≤ halfBudget 0.4949 h+threeQuartersBudget 0.4949 h := by
    unfold halfBudget threeQuartersBudget
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) G₁.le) G₂.le) (dyad_pos _).le)
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) G₃.le) (by positivity)) (dyad_pos _).le)
  unfold inverseBudget
  calc
    _ ≤ h*(960*dyad (-0.0484625*h)+256*h*dyad (-0.075*h)) :=
      mul_le_mul Lh (add_le_add h₁ h₂) budget0 h0
    _ = 960*(h*dyad (-0.0484625*h))+256*(h^2*dyad (-0.075*h)) := by ring
    _ ≤ 960*(1398*dyad (-0.0484625*1398))+256*((1398:ℝ)^2*dyad (-0.075*1398)) :=
      add_le_add (mul_le_mul_of_nonneg_left lin (by norm_num))
        (mul_le_mul_of_nonneg_left quad (by norm_num))
    _ ≤ 960*(1398*(1/(2:ℝ)^67))+256*((1398:ℝ)^2*(1/(2:ℝ)^104)) := by gcongr
    _ ≤ _ := by norm_num

/-- Once the physical caps for a set of occupied boxes are available,
apply the same ray bound starting at binary height 1398. -/
theorem sum_on_ray {n : ℕ} {T : Finset Cell} {rho : Cell → ℝ} {r : ℝ}
    (xp : 0 < reference n) (height : 1398 ≤ height2 n)
    (rad : (0.4949:ℝ)*dyad (height2 n/2) ≤ r)
    (rho0 : ∀ k ∈ T, 0 ≤ rho k) (unit : ∀ k ∈ T, rho k ≤ 1)
    (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*height2 n)
    (short : ∀ k ∈ T, (k.2:ℝ) ≤ 0.15615*height2 n) :
    (∑ k ∈ T, ImprovedIdentityInverse.normalizedPrice (2^k.1) (2^k.2) (reference n) r (rho k)) ≤
      0.000000000001/logReference n := by
  let h := height2 n
  have hpos : 0 < h := (by norm_num : (0:ℝ) < 1398).trans_le height
  have L : logReference n = h*log 2 := (height2_log n).symm
  have Lp : 0 < logReference n := L ▸ mul_pos hpos (log_pos (by norm_num))
  have X : reference n = dyad h := by unfold dyad; rw [rpow_def_of_pos (by norm_num),mul_comm,← L,exp_log xp]
  rw [X]
  have s := normalized_sum T hpos.le (by norm_num) rad rho0 unit area short
  refine s.trans ?_
  apply (le_div_iff₀ Lp).mpr
  rw [mul_comm,L]
  exact inverse_budget_ray height

#print axioms mixed_moment
#print axioms level_moment
#print axioms normalized_sum
#print axioms inverse_budget_ray
#print axioms sum_on_ray

end
end OppermannP2.ImprovedInverseMoments

import OppermannP2.Analytic.ScoreSieveSharpRectangle
import OppermannP2.Analytic.ScoreSieveLagBalance

/-! Choose the lag on the actual odd tent. A common fold changes the
reciprocal scale, while the positive scale depends on the radius. -/

namespace OppermannP2.ScoreSieveOddTent

open Finset Real ScoreSieveLagBalance BrunFourier

noncomputable section

private theorem axis_card_le {I : Finset ℕ} {T : ℕ} (inBox : I ⊆ Ico T (2*T)) : (I.card:ℝ) ≤ T := by
  have h := card_le_card inBox
  rw [Nat.card_Ico, show 2*T-T=T by omega] at h
  exact_mod_cast h

private theorem rectangle_trivial_cards {windowSize A fold T P : ℕ} (widthTwo : 2 ≤ windowSize)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (iBox : I ⊆ Ico T (2*T)) (jBox : J ⊆ Ico P (2*P))
    (aNorm : ∀ m ∈ I, ‖a m‖ ≤ 1) (bNorm : ∀ n ∈ J, ‖b n‖ ≤ 1)
    (fits : ∀ m ∈ I, ∀ n ∈ J, 0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n) ≤ A) :
    let D : ℝ := (T:ℝ)*P
    ‖rectangle windowSize A fold I J a b‖ ≤
      ((I.card:ℝ)*J.card)*min 1 (2*fold*D/halfRadius windowSize) := by
  intro D
  let Q := min (1:ℝ) (2*fold*D/halfRadius windowSize)
  have rNe : (halfRadius windowSize:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    unfold halfRadius
    omega)
  have cell (m : ℕ) (hm : m ∈ I) (n : ℕ) (hn : n ∈ J) :
      ‖a m*b n*(discrepancy windowSize A (fold*(m*n)):ℂ)‖ ≤ Q := by
    obtain ⟨dp,odd,cap⟩ := fits m hm n hn
    have bound := abs_discrepancy_le widthTwo odd dp cap
    have upper₁ : (m:ℝ) ≤ 2*T := by exact_mod_cast (mem_Ico.mp (iBox hm)).2.le
    have upper₂ : (n:ℝ) ≤ 2*P := by exact_mod_cast (mem_Ico.mp (jBox hn)).2.le
    have step := mul_le_mul upper₁ upper₂ (Nat.cast_nonneg _) (by positivity)
    have upper : ((fold*(m*n):ℕ):ℝ)/(2*halfRadius windowSize) ≤ 2*fold*D/halfRadius windowSize := by
      push_cast
      calc
        _ ≤ (fold:ℝ)*((2*T)*(2*P))/(2*halfRadius windowSize) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left step (Nat.cast_nonneg _)) (by positivity)
        _ = _ := by dsimp [D]; field_simp [rNe]
    have ab : ‖a m‖*‖b n‖ ≤ 1 := by
      simpa only [one_mul] using mul_le_mul (aNorm m hm) (bNorm n hn) (norm_nonneg _) zero_le_one
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) ab).trans (bound.trans (min_le_min le_rfl upper))
  calc
    _ ≤ ∑ m ∈ I, ∑ n ∈ J, ‖a m*b n*(discrepancy windowSize A (fold*(m*n)):ℂ)‖ := by
      unfold rectangle
      exact (norm_sum_le ..).trans (sum_le_sum fun _ _ => norm_sum_le ..)
    _ ≤ ∑ _ ∈ I, ∑ _ ∈ J, Q := sum_le_sum fun m hm => sum_le_sum fun n hn => cell m hm n hn
    _ = ((I.card:ℝ)*J.card)*Q := by simp only [sum_const,nsmul_eq_mul]; ring

theorem rectangle_trivial {windowSize A fold T P : ℕ} (widthTwo : 2 ≤ windowSize)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (iBox : I ⊆ Ico T (2*T)) (jBox : J ⊆ Ico P (2*P))
    (aNorm : ∀ m ∈ I, ‖a m‖ ≤ 1) (bNorm : ∀ n ∈ J, ‖b n‖ ≤ 1)
    (fits : ∀ m ∈ I, ∀ n ∈ J, 0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n) ≤ A) :
    let D : ℝ := (T:ℝ)*P
    ‖rectangle windowSize A fold I J a b‖ ≤ D * min 1 (2*fold*D/halfRadius windowSize) := by
  intro D
  apply (rectangle_trivial_cards widthTwo I J a b iBox jBox aNorm bNorm fits).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (axis_card_le iBox) (axis_card_le jBox) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by positivity)

/-- Uniform price on any pair of integer axes, including short
rectangles. The three scale inequalities are supplied by the dyadic
geometry of the selected modulus. -/
theorem rectangle_adaptive_density {windowSize A fold T P : ℕ} (widthTwo : 2 ≤ windowSize)
    (foldPos : 0 < fold) (tp : 0 < T) (pp : 0 < P)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (iBox : I ⊆ Ico T (2*T)) (jBox : J ⊆ Ico P (2*P))
    (aNorm : ∀ m ∈ I, ‖a m‖ ≤ 1) (bNorm : ∀ n ∈ J, ‖b n‖ ≤ 1)
    (fits : ∀ m ∈ I, ∀ n ∈ J, 0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n) ≤ A)
    {X B₁ C B₃ : ℝ} (xp : 0 < X) (lo : X/2 ≤ A) (hi : (A:ℝ)+2*halfRadius windowSize ≤ X)
    (oneNN : 0 ≤ B₁) (cNN : 0 ≤ C) (threeNN : 0 ≤ B₃)
    {ρ τ : ℝ} (rho : ρ ∈ Set.Icc 0 1) (tau : τ ∈ Set.Icc 0 1)
    (iDensity : (I.card:ℝ) ≤ τ*T) (jDensity : (J.card:ℝ) ≤ ρ*P)
    (diag : (T:ℝ)*P*T ≤ B₁^2)
    (bandwidth : X*((T:ℝ)*P)^4*P ≤ (halfRadius windowSize:ℝ)*C^6)
    (reciprocal : (fold:ℝ)*((T:ℝ)*P)^3*P ≤ X*B₃^2)
    (radius : fold=1 → 200*max B₁ (max ((9/8:ℝ)*C) B₃) ≤ halfRadius windowSize) :
    let B := max B₁ (max ((9/8:ℝ)*C) B₃)
    ‖rectangle windowSize A fold I J a b‖ ≤
      sqrt (ρ*τ)*((if fold=1 then 3.64*(B₁+B₃)+4.94*C else 4*(B₁+B₃)+16*C) + 50*sqrt (B*B₃)) := by
  intro B
  let D : ℝ := (T:ℝ)*P
  let r : ℝ := halfRadius windowSize
  let N : ℕ := if fold=1 then 100 else 16
  let a₀ : ℝ := if fold=1 then 2.57 else 2.63
  have rNat : 0 < halfRadius windowSize := by unfold halfRadius; omega
  have rPos : 0 < r := Nat.cast_pos.mpr rNat
  have tpR : (0:ℝ) < T := Nat.cast_pos.mpr tp
  have ppR : (0:ℝ) < P := Nat.cast_pos.mpr pp
  have fpR : (0:ℝ) < fold := Nat.cast_pos.mpr foldPos
  have dp : 0 < D := mul_pos tpR ppR
  have b₁ : B₁ ≤ B := le_max_left _ _
  have b₃ : B₃ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have bc : (9/8:ℝ)*C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have bp : 0 < B := by
    by_contra! contra
    have zero : B₁ = 0 := le_antisymm (b₁.trans contra) oneNN
    rw [zero, zero_pow (by decide : 2 ≠ 0)] at diag
    exact not_le_of_gt (by positivity : 0 < (T:ℝ)*P*T) diag
  have bLe : B ≤ B₁+(9/8:ℝ)*C+B₃ := by
    exact max_le (by linarith only [cNN,threeNN])
      (max_le (by linarith only [oneNN,threeNN]) (by linarith only [oneNN,cNN]))
  have nPos : 0 < N := by by_cases foldOne : fold=1 <;> simp [N,foldOne]
  have dimension : (T:ℝ)*P*T ≤ B^2 := diag.trans (pow_le_pow_left₀ oneNN b₁ 2)
  by_cases long : (N:ℝ)*B^2 ≤ D^2
  · obtain ⟨R, rlo, rhi, lagUpper, lagLower⟩ := choose_lag tp pp nPos bp dimension long
    have rp : 0 < R := nPos.trans_le rlo
    have rpR : (0:ℝ) < R := Nat.cast_pos.mpr rp
    have base := rectangle_D7 widthTwo foldPos tp rp rhi I J a b iBox jBox aNorm bNorm fits
      xp lo hi rho.1 tau.1 iDensity jDensity
    dsimp only at base
    have lagLoose : D^2 ≤ 2*(R:ℝ)*B^2 := lagLower.trans (by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg B)
      apply mul_le_mul_of_nonneg_right _ rpR.le
      by_cases foldOne : fold=1 <;> norm_num [N,foldOne])
    have neg := reciprocal_cost dp ppR rpR xp fpR bp threeNN (by exact_mod_cast rhi)
      lagLoose reciprocal
    have diagCost : (2.55:ℝ)^2*(D^2/R) ≤ a₀^2*B^2 := by
      have h : D^2/R ≤ (1+(N:ℝ)⁻¹)*B^2 := (div_le_iff₀ rpR).mpr (lagLower.trans_eq (by ring))
      have q := mul_le_mul_of_nonneg_left h (show 0 ≤ (2.55:ℝ)^2 by positivity)
      have c : (2.55:ℝ)^2*(1+(N:ℝ)⁻¹) ≤ a₀^2 := by
        by_cases foldOne : fold=1 <;> norm_num [N,a₀,foldOne]
      exact (q.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right c (sq_nonneg B))
    have plus := positive_scale tpR ppR rPos xp bp rpR.le cNN lagUpper bandwidth
    rw [sqrt_mul (mul_nonneg rho.1 tau.1), mul_assoc] at base
    apply base.trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    rw [mul_add]
    apply add_le_add _ (by simpa only [D, mul_assoc] using neg)
    have main :
        halfTentClosedSquare (X/(2*r)) (D^2/R) ((4/15:ℝ)*T*P^2*sqrt ((R:ℝ)/P)) 0 ≤
          a₀^2*B^2+18*C^3/B := by
      unfold halfTentClosedSquare
      simpa only [mul_zero,zero_div,add_zero] using add_le_add diagCost plus
    apply (mul_le_mul_of_nonneg_left (sqrt_le_sqrt main) (sqrt_nonneg _)).trans
    by_cases foldOne : fold=1
    · rw [ite_eq_left foldOne]
      have inflate : 1+(R:ℝ)/P ≤ 1+(B₁/B)^2 := by
        apply add_le_add_right
        rw [div_pow, div_le_div_iff₀ ppR (sq_pos_of_pos bp)]
        exact lagUpper.trans (by
          have h := mul_le_mul_of_nonneg_right diag ppR.le
          nlinarith only [h])
      rw [show a₀=(2.57:ℝ) by simp [a₀,foldOne]]
      exact (mul_le_mul_of_nonneg_right (sqrt_le_sqrt inflate) (sqrt_nonneg _)).trans
        (joint_principal oneNN cNN threeNN bp)
    · rw [ite_eq_right foldOne]
      have inflate : 1+(R:ℝ)/P ≤ 2 := by
        have h := (div_le_one ppR).mpr (by exact_mod_cast rhi : (R:ℝ) ≤ P)
        linarith only [h]
      rw [show a₀=(2.63:ℝ) by simp [a₀,foldOne]]
      exact (mul_le_mul_of_nonneg_right (sqrt_le_sqrt inflate) (sqrt_nonneg _)).trans
        (folded_principal oneNN cNN threeNN bp)
  · have trivial := rectangle_trivial_cards widthTwo I J a b iBox jBox aNorm bNorm fits
    have sparseCount : (I.card:ℝ)*J.card ≤ sqrt (ρ*τ)*D := by
      have nt := mul_nonneg rho.1 tau.1
      have atMostOne : ρ*τ ≤ 1 := (mul_le_mul rho.2 tau.2 tau.1 zero_le_one).trans_eq (one_mul 1)
      have atMostSqrt : ρ*τ ≤ sqrt (ρ*τ) :=
        (le_sqrt nt nt).mpr (by rw [pow_two]; exact mul_le_of_le_one_left nt atMostOne)
      have count := mul_le_mul iDensity jDensity (Nat.cast_nonneg _) (mul_nonneg tau.1 tpR.le)
      exact (count.trans_eq (by dsimp [D]; ring)).trans (mul_le_mul_of_nonneg_right atMostSqrt dp.le)
    have triv := trivial.trans (mul_le_mul_of_nonneg_right sparseCount
      (show 0 ≤ min (1:ℝ) (2*fold*D/r) by positivity))
    rw [mul_assoc] at triv
    apply triv.trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    by_cases foldOne : fold=1
    · rw [ite_eq_left foldOne]
      have short : D ≤ 10*B := by
        apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
        norm_num [N,foldOne,mul_pow] at long ⊢
        exact long.le
      have p : D * min 1 (2*(fold:ℝ)*D/r) ≤ 2*D^2/r := by
        apply (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (2*(fold:ℝ)*D/r)) dp.le).trans_eq
        rw [foldOne, Nat.cast_one]
        ring
      apply p.trans
      have cost : 2*D^2/r ≤ B := by
        apply (div_le_iff₀ rPos).mpr
        have q := pow_le_pow_left₀ dp.le short 2
        have h := mul_le_mul_of_nonneg_left (radius foldOne) bp.le
        nlinarith only [q,h]
      exact cost.trans (by linarith only [bLe,oneNN,threeNN,cNN,sqrt_nonneg (B*B₃)])
    · rw [ite_eq_right foldOne]
      have short : D ≤ 4*B := by
        apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
        norm_num [N,foldOne,mul_pow] at long ⊢
        exact long.le
      have p := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (2*(fold:ℝ)*D/r)) dp.le
      rw [mul_one] at p
      exact p.trans (by linarith only [short,bLe,cNN,sqrt_nonneg (B*B₃)])

theorem rectangle_adaptive {windowSize A fold T P : ℕ} (widthTwo : 2 ≤ windowSize)
    (foldPos : 0 < fold) (tp : 0 < T) (pp : 0 < P)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (iBox : I ⊆ Ico T (2*T)) (jBox : J ⊆ Ico P (2*P))
    (aNorm : ∀ m ∈ I, ‖a m‖ ≤ 1) (bNorm : ∀ n ∈ J, ‖b n‖ ≤ 1)
    (fits : ∀ m ∈ I, ∀ n ∈ J, 0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n) ≤ A)
    {X B₁ C B₃ : ℝ} (xp : 0 < X) (lo : X/2 ≤ A) (hi : (A:ℝ)+2*halfRadius windowSize ≤ X)
    (oneNN : 0 ≤ B₁) (cNN : 0 ≤ C) (threeNN : 0 ≤ B₃)
    (diag : (T:ℝ)*P*T ≤ B₁^2)
    (bandwidth : X*((T:ℝ)*P)^4*P ≤ (halfRadius windowSize:ℝ)*C^6)
    (reciprocal : (fold:ℝ)*((T:ℝ)*P)^3*P ≤ X*B₃^2)
    (radius : fold=1 → 200*max B₁ (max ((9/8:ℝ)*C) B₃) ≤ halfRadius windowSize) :
    let B := max B₁ (max ((9/8:ℝ)*C) B₃)
    ‖rectangle windowSize A fold I J a b‖ ≤
      (if fold=1 then 3.64*(B₁+B₃)+4.94*C else 4*(B₁+B₃)+16*C) + 50*sqrt (B*B₃) := by
  have h := rectangle_adaptive_density widthTwo foldPos tp pp I J a b iBox jBox aNorm bNorm fits
    xp lo hi oneNN cNN threeNN (ρ:=1) (τ:=1) ⟨zero_le_one,le_rfl⟩ ⟨zero_le_one,le_rfl⟩
    (by simpa only [one_mul] using axis_card_le iBox)
    (by simpa only [one_mul] using axis_card_le jBox) diag bandwidth reciprocal radius
  simpa only [one_mul,sqrt_one] using h

#print axioms rectangle_trivial
#print axioms rectangle_adaptive_density
#print axioms rectangle_adaptive

end
end OppermannP2.ScoreSieveOddTent

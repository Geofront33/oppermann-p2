import OppermannP2.Analytic.ScoreSieveCoprime
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Actual quotient axes and the homogeneous scale changes of a
cross-axis Möbius fold. -/

namespace OppermannP2.ScoreSieveCoprime

open Finset Real

/-- The integer rectangle containing the quotient of one original axis. -/
noncomputable def quotientBase (M e : ℕ) : ℕ := ⌈(M:ℝ)/e⌉₊

theorem dividedAxis_box {rows : Finset ℕ} {M e : ℕ} (ep : 0 < e)
    (box : rows ⊆ Ico M (2*M)) :
    dividedAxis rows e ⊆ Ico (quotientBase M e) (2*quotientBase M e) := by
  intro q hq
  obtain ⟨lo,hi⟩ := mem_Ico.mp (box (mem_dividedAxis ep |>.mp hq))
  have epR : (0:ℝ) < e := Nat.cast_pos.mpr ep
  have loR : (M:ℝ) ≤ (e:ℝ)*q := by exact_mod_cast lo
  have hiR : (e:ℝ)*q < 2*(M:ℝ) := by exact_mod_cast hi
  refine mem_Ico.mpr ⟨Nat.ceil_le.mpr ?_, ?_⟩
  · exact (div_le_iff₀ epR).mpr (loR.trans_eq (mul_comm ..))
  · have upper : (q:ℝ) < 2*((M:ℝ)/e) := by
      rw [← mul_div_assoc]
      exact (lt_div_iff₀ epR).mpr ((mul_comm ..).trans_lt hiR)
    have up : (q:ℝ) < 2*(quotientBase M e:ℝ) := upper.trans_le
      (mul_le_mul_of_nonneg_left (Nat.le_ceil ((M:ℝ)/e)) (by norm_num))
    exact_mod_cast up

theorem quotientBase_pos {M e : ℕ} (mp : 0 < M) (ep : 0 < e) : 0 < quotientBase M e := by
  unfold quotientBase
  exact Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr mp) (Nat.cast_pos.mpr ep))

theorem divisor_lt_axis {rows : Finset ℕ} {M e : ℕ} (ep : 0 < e) (mp : 0 < M)
    (box : rows ⊆ Ico M (2*M)) (nonempty : (dividedAxis rows e).Nonempty) : e < 2*M := by
  obtain ⟨q,hq⟩ := nonempty
  obtain ⟨lo,hi⟩ := mem_Ico.mp (box (mem_dividedAxis ep |>.mp hq))
  have qp : 0 < q := by
    by_contra! t
    have zero : q = 0 := by omega
    simp [zero] at lo
    omega
  exact (Nat.le_mul_of_pos_right _ qp).trans_lt hi

theorem quotientBase_minor {M e : ℕ} (ep : 0 < e) (small : 16*e ≤ M) :
    (quotientBase M e:ℝ) ≤ (17/16:ℝ)*((M:ℝ)/e) := by
  have smallR : (16:ℝ)*e ≤ M := by exact_mod_cast small
  have lo : (16:ℝ) ≤ (M:ℝ)/e := (le_div_iff₀ (Nat.cast_pos.mpr ep)).mpr smallR
  have nn : (0:ℝ) ≤ (M:ℝ)/e := div_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg e)
  have up := Nat.ceil_lt_add_one nn
  unfold quotientBase
  linarith only [lo,up]

theorem quotientBase_major {M e : ℕ} (ep : 0 < e) (within : e ≤ 2*M) :
    (quotientBase M e:ℝ) ≤ 2*((M:ℝ)/e) := by
  let x : ℝ := (M:ℝ)/e
  have half : (1/2:ℝ) ≤ x := by
    have h : (e:ℝ) ≤ 2*M := by exact_mod_cast within
    apply (le_div_iff₀ (Nat.cast_pos.mpr ep)).mpr
    linarith only [h]
  change (⌈x⌉₊:ℝ) ≤ 2*x
  by_cases low : x ≤ 1
  · have up : ⌈x⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa only [Nat.cast_one] using low)
    have upR : (⌈x⌉₊:ℝ) ≤ 1 := by exact_mod_cast up
    linarith only [half,upR]
  · have up := Nat.ceil_lt_add_one (show 0 ≤ x by linarith only [half])
    have ge : 1 ≤ x := le_of_lt (lt_of_not_ge low)
    linarith only [ge,up]

/-- Homogeneity before taking roots. After folding both axes by (e)
the odd-tent divisor is multiplied by (e^2). -/
theorem fold_power_scales {T P T' P' s e X : ℝ}
    (tn : 0 ≤ T) (pn : 0 ≤ P) (tn' : 0 ≤ T') (pn' : 0 ≤ P') (sn : 0 ≤ s)
    (xn : 0 ≤ X) (tb : T' ≤ s*T) (pb : P' ≤ s*P) :
    T'*P'*T' ≤ s^3*(T*P*T) ∧
    X*(T'*P')^4*P' ≤ s^9*(X*(T*P)^4*P) ∧
    e^2*(T'*P')^3*P' ≤ e^2*s^7*((T*P)^3*P) := by
  have area : T'*P' ≤ s^2*(T*P) := by
    exact (mul_le_mul tb pb pn' (mul_nonneg sn tn)).trans_eq (by ring)
  have areaNonneg : 0 ≤ T'*P' := mul_nonneg tn' pn'
  constructor
  · exact (mul_le_mul area tb tn' (by positivity)).trans_eq (by ring)
  constructor
  · have power := pow_le_pow_left₀ areaNonneg area 4
    exact (mul_le_mul (mul_le_mul_of_nonneg_left power xn) pb pn' (by positivity)).trans_eq (by ring)
  · have power := pow_le_pow_left₀ areaNonneg area 3
    exact (mul_le_mul (mul_le_mul_of_nonneg_left power (sq_nonneg e)) pb pn' (by positivity)).trans_eq
      (by ring)

/-- Transfer all three rectangle budgets to a box containing the quotient axes. -/
theorem quotient_budgets {T P T' P' s e X r B₁ C B₃ : ℝ}
    (tn : 0 ≤ T) (pn : 0 ≤ P) (tn' : 0 ≤ T') (pn' : 0 ≤ P') (sn : 0 ≤ s)
    (xn : 0 ≤ X) (tb : T' ≤ s*T) (pb : P' ≤ s*P)
    (diag : T*P*T ≤ B₁^2) (bandwidth : X*(T*P)^4*P ≤ r*C^6)
    (reciprocal : (T*P)^3*P ≤ X*B₃^2) :
    let scale := (sqrt s)^3
    let lagScale := e*(sqrt s)^7
    T'*P'*T' ≤ (scale*B₁)^2 ∧
      X*(T'*P')^4*P' ≤ r*(scale*C)^6 ∧
      e^2*(T'*P')^3*P' ≤ X*(lagScale*B₃)^2 := by
  dsimp only
  obtain ⟨h₁,h₂,h₃⟩ := fold_power_scales tn pn tn' pn' sn xn tb pb (e:=e)
  have root : (sqrt s)^2 = s := sq_sqrt sn
  refine ⟨h₁.trans ?_, h₂.trans ?_, h₃.trans ?_⟩
  · calc
      s^3*(T*P*T) ≤ s^3*B₁^2 := mul_le_mul_of_nonneg_left diag (by positivity)
      _ = ((sqrt s)^3*B₁)^2 := by nth_rewrite 1 [← root]; ring
  · calc
      s^9*(X*(T*P)^4*P) ≤ s^9*(r*C^6) := mul_le_mul_of_nonneg_left bandwidth (by positivity)
      _ = r*((sqrt s)^3*C)^6 := by nth_rewrite 1 [← root]; ring
  · calc
      e^2*s^7*((T*P)^3*P) ≤ e^2*s^7*(X*B₃^2) :=
        mul_le_mul_of_nonneg_left reciprocal (by positivity)
      _ = X*(e*(sqrt s)^7*B₃)^2 := by nth_rewrite 1 [← root]; ring

/-- The reciprocal-frequency factor decays like (e⁻²) after folding. -/
theorem quotient_interaction {s e B₁ C B₃ : ℝ} (sn : 0 ≤ s) (en : 0 ≤ e)
    (third : 0 ≤ B₃) (small : e*s^2 ≤ 1) :
    let B := max B₁ (max ((9/8:ℝ)*C) B₃)
    let scale := (sqrt s)^3
    let lagScale := e*(sqrt s)^7
    let B' := max (scale*B₁) (max ((9/8:ℝ)*(scale*C)) (lagScale*B₃))
    B' ≤ scale*B ∧ sqrt (B'*(lagScale*B₃)) ≤ sqrt e*(sqrt s)^5*sqrt (B*B₃) := by
  intro B scale lagScale B'
  have scaleNN : 0 ≤ scale := by dsimp [scale]; positivity
  have lagNN : 0 ≤ lagScale := by dsimp [lagScale]; positivity
  have root : (sqrt s)^2 = s := sq_sqrt sn
  have lagEq : lagScale = (e*s^2)*scale := by
    dsimp [lagScale,scale]
    nth_rewrite 2 [← root]
    ring
  have lagLe : lagScale ≤ scale := by rw [lagEq]; exact mul_le_of_le_one_left scaleNN small
  have B₃le : B₃ ≤ B := le_max_right _ _ |>.trans (le_max_right _ _)
  have B'le : B' ≤ scale*B := by
    apply max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) scaleNN)
    refine max_le ?_ ((mul_le_mul_of_nonneg_right lagLe third).trans
      (mul_le_mul_of_nonneg_left B₃le scaleNN))
    calc
      (9/8:ℝ)*(scale*C) = scale*((9/8:ℝ)*C) := by ring
      _ ≤ scale*B := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) scaleNN
  refine ⟨B'le,(sqrt_le_sqrt (mul_le_mul_of_nonneg_right B'le (mul_nonneg lagNN third))).trans_eq ?_⟩
  have combined : scale * B * (lagScale * B₃) = (sqrt e*(sqrt s)^5)^2*(B*B₃) := by
    dsimp [scale,lagScale]
    rw [mul_pow, sq_sqrt en]
    ring
  rw [combined, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]

/-- Pay for rounding both quotient axes with one common ceiling factor. -/
theorem fold_inflation {T P e : ℕ} (tp : 0 < T) (pp : 0 < P) (big : 4001 ≤ e)
    {I J : Finset ℕ} (iBox : I ⊆ Ico T (2*T)) (jBox : J ⊆ Ico P (2*P))
    (iNE : (dividedAxis I e).Nonempty) (jNE : (dividedAxis J e).Nonempty) :
    let small := e ≤ min T P / 16
    let s : ℝ := (if small then 17/16 else 2)/e
    0 ≤ s ∧ (e:ℝ)*s^2 ≤ 1 ∧ (quotientBase T e:ℝ) ≤ s*T ∧ (quotientBase P e:ℝ) ≤ s*P ∧
      (sqrt s)^3 ≤ (if small then (1.1:ℝ) else 2.83)*(e:ℝ)^(-(3/2):ℝ) ∧
      sqrt (e:ℝ)*(sqrt s)^5 ≤ 5.7*(e:ℝ)^(-(2:ℝ)) := by
  intro small s
  let κ : ℝ := if small then 17/16 else 2
  have ep : 0 < e := by omega
  have epR : (0:ℝ) < e := Nat.cast_pos.mpr ep
  have κn : 0 ≤ κ := by by_cases h : small <;> norm_num [κ,h]
  have κmax : κ ≤ 2 := by by_cases h : small <;> norm_num [κ,h]
  have sn : 0 ≤ s := div_nonneg κn epR.le
  have es : (e:ℝ)*s^2 ≤ 1 := by
    change (e:ℝ)*(κ/e)^2 ≤ 1
    rw [show (e:ℝ)*(κ/e)^2 = κ^2/e by field_simp]
    apply (div_le_one epR).mpr
    have cap : (4:ℝ) ≤ e := by exact_mod_cast (show 4 ≤ e by omega)
    exact (pow_le_pow_left₀ κn κmax 2).trans (by simpa only [show (2:ℝ)^2 = 4 by norm_num] using cap)
  have scaled (M : ℕ) (mp : 0 < M) (minimum : min T P ≤ M) (rows : Finset ℕ)
      (box : rows ⊆ Ico M (2*M)) (ne : (dividedAxis rows e).Nonempty) : (quotientBase M e:ℝ) ≤ s*M := by
    change _ ≤ (κ/e)*M
    rw [div_mul_eq_mul_div, mul_div_assoc]
    by_cases h : small
    · rw [show κ = (17/16:ℝ) by simp [κ,h]]
      apply quotientBase_minor ep
      change e ≤ min T P / 16 at h
      omega
    · rw [show κ = (2:ℝ) by simp [κ,h]]
      exact quotientBase_major ep (divisor_lt_axis ep mp box ne).le
  refine ⟨sn,es,scaled T tp (min_le_left ..) I iBox iNE,scaled P pp (min_le_right ..) J jBox jNE,?_,?_⟩
  · have bound : (sqrt κ)^3 ≤ if small then (1.1:ℝ) else 2.83 := by
      apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
      rw [show ((sqrt κ)^3)^2 = κ^3 by
        calc
          _ = ((sqrt κ)^2)^3 := by ring
          _ = _ := by rw [sq_sqrt κn]]
      by_cases h : small <;> norm_num [κ,h]
    change (sqrt (κ/e))^3 ≤ _
    rw [sqrt_div κn, div_pow, sqrt_eq_rpow (e:ℝ), ← rpow_mul_natCast epR.le,
      rpow_neg epR.le, div_eq_mul_inv]
    rw [show (1/2:ℝ)*(3:ℕ) = 3/2 by norm_num]
    exact mul_le_mul_of_nonneg_right bound (inv_nonneg.mpr (rpow_nonneg epR.le _))
  · have bound : (sqrt κ)^5 ≤ (5.7:ℝ) := by
      apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by norm_num)
      rw [show ((sqrt κ)^5)^2 = κ^5 by
        calc
          _ = ((sqrt κ)^2)^5 := by ring
          _ = _ := by rw [sq_sqrt κn]]
      exact (pow_le_pow_left₀ κn κmax 5).trans (by norm_num)
    change sqrt (e:ℝ)*(sqrt (κ/e))^5 ≤ _
    have fifth : (sqrt (e:ℝ))^5 = (e:ℝ)^2*sqrt (e:ℝ) := by
      calc
        _ = ((sqrt (e:ℝ))^2)^2*sqrt (e:ℝ) := by ring
        _ = _ := by rw [sq_sqrt epR.le]
    rw [sqrt_div κn, div_pow, fifth, rpow_neg epR.le, show (e:ℝ)^(2:ℝ) = (e:ℝ)^2 by norm_num]
    have rootPos := sqrt_pos.mpr epR
    calc
      _ = (sqrt κ)^5*((e:ℝ)^2)⁻¹ := by field_simp [epR.ne',rootPos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right bound (by positivity)

#print axioms dividedAxis_box
#print axioms divisor_lt_axis
#print axioms quotientBase_minor
#print axioms quotientBase_major
#print axioms fold_power_scales
#print axioms quotient_budgets
#print axioms quotient_interaction
#print axioms fold_inflation

end OppermannP2.ScoreSieveCoprime

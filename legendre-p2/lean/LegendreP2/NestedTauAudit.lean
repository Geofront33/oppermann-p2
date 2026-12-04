module

public import LegendreP2.NestedTau
public import LegendreP2.NestedBJSPublished

@[expose] public section

namespace LegendreP2.NestedTau
open NestedBJS
noncomputable section

/-- Lemma 9 (22) in arXiv v6 fails with the printed γ₂=exp(2−2)=1:
the choices s₀=2 and s=11/5 satisfy exactly 2≤s≤s₀+0.2. -/
theorem printed_gamma_counterexample : Real.exp (2-2)*h7 (11/5) < h7 (11/5-1) := by
  norm_num [h7]

/-- The corrected band exponent follows directly from BJS (7) on the
enumerated lower-s bands of (22), including the right endpoint. -/
theorem gamma_band {s a : ℝ} (ha : a≤2.8) (hs : 2≤s) (hi : s≤a+0.2) :
    h7 (s-1) ≤ Real.exp (a+0.2-2)*h7 s := by
  have small : s-1≤2 := by linarith
  have s3 : s≤3 := by linarith
  rw [h7,if_pos small,h7]; split_ifs with h
  · rw [←Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  · rw [←Real.exp_add]; apply Real.exp_le_exp.mpr; linarith

/-- The upper band of (22) has the stated constant 4e/3 on the full
half-line s≥3. -/
theorem gamma_above_three {s : ℝ} (hs : 3≤s) : h7 (s-1) ≤ 4*Real.exp 1/3*h7 s := by
  have pos : 0<s := by linarith
  have xp : 0<s-1 := by linarith
  have h3 (x : ℝ) (hx : 3≤x) : h7 x=(3/x)*Real.exp (-x) := by
    unfold h7
    rw [if_neg (by linarith)]
    split_ifs with a
    · obtain rfl : x=3 := by linarith
      norm_num
    · rfl
  have e : Real.exp (-(s-1))=Real.exp 1*Real.exp (-s) := by rw [←Real.exp_add]; congr 1; ring
  rw [h3 _ hs]
  by_cases mid : s≤4
  · have val : h7 (s-1)=Real.exp (-(s-1)) := by
      unfold h7; split_ifs with a d
      · have : s-1=2 := by linarith
        rw [this]
      · rfl
      · linarith
    rw [val,e]; field_simp
    exact mid
  · rw [h3 _ (by linarith),e]; field_simp
    linarith only [mid]

/-- The low-range boundary estimate (23) for the corrected recurrence. -/
theorem gamma_low_boundary {s : ℝ} (hs : 1≤s) (hs3 : s≤3) : (3/s)*h7 2 ≤ 3*h7 s := by
  have sp : 0<s := by linarith
  have val : h7 2=Real.exp (-2) := by norm_num [h7]
  rw [val,h7]; split_ifs with h
  · exact mul_le_mul_of_nonneg_right ((div_le_iff₀ sp).mpr (by linarith)) (Real.exp_pos _).le
  · have logb := Real.le_log_one_add_of_nonneg (x:=s-1) (by linarith)
    rw [show 1+(s-1)=s by ring] at logb
    have ln : s-2≤Real.log s := le_trans ((le_div_iff₀ (by linarith : 0<s-1+2)).mpr
      (by nlinarith only [mul_nonneg sp.le (sub_nonneg.mpr hs3)])) logb
    have eb := (Real.exp_le_exp.mpr ln).trans_eq (Real.exp_log sp)
    have eqn : Real.exp (-2)=Real.exp (s-2)*Real.exp (-s) := by rw [←Real.exp_add]; congr 1; ring
    rw [eqn]; field_simp
    exact eb

/-- The J(k) appearing in BJS Lemma 14 with κ₂=0.9607. -/
def J (e g : ℝ) (k : ℕ) := let a := 0.9607+(g+0.9607)*e
  a+8*Real.exp 1/6*(0.9607/a)^(k-2)+2*(2+e)/3*0.9607^(k-1)/a^(k-2)

/-- With either the published or corrected γ₂, the proposed cutoffs 499
and 502 yield ratios above one for ε=.00012 and also for ε=1/2000.
The corrected tail bound in NestedTau uses a different geometric series. -/
theorem J_above_one {e g : ℝ} (ep : 0≤e) (eh : e≤1/2000) (gp : 0≤g) (gh : g≤1.222) (k : ℕ) (hk : k≤502) :
    1<J e g k := by
  let a := 0.9607+(g+0.9607)*e
  have ap : 0<a := by dsimp [a]; positivity
  have aw : a≤0.962 := by
    dsimp [a]; nlinarith only [mul_le_mul (show g+0.9607≤1.222+0.9607 by linarith) eh ep (by norm_num : (0:ℝ)≤1.222+0.9607)]
  have ratio : (0.998:ℝ)≤0.9607/a := (le_div_iff₀ ap).mpr (by linarith only [aw])
  have fin : (0.3:ℚ) ≤ 0.998^500 := by decide +kernel
  have re : (0.3:ℝ)≤0.998^500 := by have hh := (Rat.cast_le (K:=ℝ)).mpr fin; push_cast at hh; norm_num at hh ⊢; exact hh
  have relax := re.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : k-2≤500)).trans
    (pow_le_pow_left₀ (by norm_num) ratio _))
  have extra : 0≤2*(2+e)/3*0.9607^(k-1)/a^(k-2) := by positivity
  change 1<a+8*Real.exp 1/6*(0.9607/a)^(k-2)+2*(2+e)/3*0.9607^(k-1)/a^(k-2)
  nlinarith only [mul_le_mul_of_nonneg_left relax (by positivity : 0≤8*Real.exp 1/6),Real.exp_one_gt_d9,extra,ap]

theorem J_actual (corr : Bool) (k : ℕ) (hk : k≤502) : 1<J (eps:ℝ) (gamma corr 0) k ∧ 1<J (1/2000) (gamma corr 0) k := by
  have gp : 0≤gamma corr 0 := by unfold gamma; split_ifs <;> positivity
  have gh : gamma corr 0≤1.222 := by
    have H := gamma_hi corr 0
    rw [show highGamma 0=1.222 by decide +kernel] at H
    norm_num at H ⊢; exact H
  exact ⟨J_above_one (by norm_num [eps]) (by norm_num [eps]) gp gh k hk,J_above_one (by norm_num) le_rfl gp gh k hk⟩

end
end LegendreP2.NestedTau

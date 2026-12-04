module

public import LegendreP2.NestedLayers
public import LegendreP2.NestedDampingIntegral

@[expose] public section

namespace LegendreP2.NestedLayers
open Set Real MeasureTheory NestedBJS NestedDamping

noncomputable section

/-- b bounds the entire normalized graph of the original nth BJS component
on the half-line where that component is defined in the paper. -/
def UniformBound (n : ℕ) (b : ℝ) : Prop := ∀ s : ℝ, start n ≤ s →
  fn n s ≤ 2*exp 2*b*h7 s

theorem h7_pos (s : ℝ) : 0 < h7 s := by
  unfold h7
  split_ifs with h2 h3
  · exact exp_pos _
  · exact exp_pos _
  · have hs : 0 < s := by linarith
    positivity

private theorem previous_start {n : ℕ} {s : ℝ} (h : start (n+1) ≤ s) :
    start n ≤ A (n+1) s - 1 := by
  by_cases hn : Odd n
  · have h' : ¬Odd (n+1) := by simpa only [Nat.odd_add_one, not_not]
    simp only [A, start, if_pos hn, if_neg h'] at h ⊢
    linarith
  · have h' := Nat.odd_add_one.mpr hn
    simp only [A, start, if_neg hn, if_pos h'] at h ⊢
    linarith only [le_max_left (3:ℝ) s]

/-- Compare a true layer integral with H at its true lower integration limit. -/
theorem step_majorant {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (ub : UniformBound n b)
    {s : ℝ} (hs : start (n+1) ≤ s) :
    s*fn (n+1) s ≤ (2*exp 2*b)*H (A (n+1) s) := by
  rw [step_integral hn hs, H, ←integral_const_mul]
  apply setIntegral_mono_on (integrable n).integrableOn ((h_integrable _).const_mul _)
    measurableSet_Ioi
  intro t ht
  exact ub t ((previous_start hs).trans ht.out.le)

private theorem cap (n : ℕ) {s : ℝ} (hs : start n ≤ s) :
    H (A n s) ≤ 0.9607*s*h7 s := by
  have h1 := (one_le_start n).trans hs
  have big {s : ℝ} (h2 : 2 ≤ s) : H s ≤ 0.9607*s*h7 s := by
    have h := lemma10 (i:=0) (s:=s) (by norm_num [base]; exact h2)
    norm_num [NestedTau.kappa] at h
    linarith only [h]
  by_cases odd : Odd n
  · rw [A, if_pos odd]
    by_cases high : 3 ≤ s
    · rw [max_eq_right high]
      exact big (by linarith)
    · have low := le_of_not_ge high
      rw [max_eq_left low]
      have small := lemma10_small h1 low
      have p := mul_nonneg (by linarith : 0≤s) (h7_pos s).le
      linarith only [small,p]
  · simp only [start, if_neg odd] at hs
    simpa only [A, if_neg odd] using big hs

theorem contraction {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 ≤ b) (ub : UniformBound n b) :
    UniformBound (n+1) (0.9607*b) := by
  intro s hs
  have g := step_majorant hn ub hs
  have v := mul_le_mul_of_nonneg_left (cap _ hs) (show 0 ≤ 2*exp 2*b by positivity)
  have sp : 0 < s := (by norm_num : (0:ℝ)<1).trans_le ((one_le_start _).trans hs)
  apply le_of_mul_le_mul_left (a:=s) _ sp
  calc
    _ ≤ _ := g.trans v
    _ = _ := by ring

theorem first_bound : UniformBound 1 1 := by
  intro s hs
  have h1 := (one_le_start 1).trans hs
  have sp : 0 < s := by linarith
  rw [one_eq h1]
  by_cases h2 : s ≤ 2
  · simp only [h7, if_pos h2, mul_one]
    have id : exp 2*exp (-2) = 1 := by rw [← exp_add]; norm_num
    rw [mul_assoc, id, mul_one]
    apply (div_le_iff₀ sp).mpr
    exact max_le (by linarith) (by linarith)
  · by_cases h3 : s ≤ 3
    · simp only [h7, if_neg h2, if_pos h3, mul_one]
      have lo : max 0 (3-s)/s ≤ 1/2 := by
        apply (div_le_iff₀ sp).mpr
        exact max_le (by linarith) (by linarith)
      have cmp := exp_le_exp.mpr (show (-1:ℝ) ≤ 2-s by linarith)
      have gb : (1/2:ℝ) ≤ 2*exp (-1) := by
        rw [exp_neg]
        rw [←div_eq_mul_inv]
        apply (le_div_iff₀ (exp_pos _)).mpr
        linarith only [exp_one_lt_three]
      calc
        _ ≤ _ := lo.trans gb
        _ ≤ 2*exp (2-s) := by linarith
        _ = _ := by rw [sub_eq_add_neg, exp_add]; ring
    · rw [max_eq_left (by linarith : 3-s ≤ 0), zero_div]
      exact mul_nonneg (by positivity) (h7_pos _).le

/-- All higher layers after any independently verified numerical range. -/
theorem iterate {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 ≤ b) (ub : UniformBound n b)
    (j : ℕ) : UniformBound (n+j) ((0.9607:ℝ)^j*b) := by
  induction j with
  | zero => simpa using ub
  | succ j ih =>
    have step := contraction (show 1≤n+j by omega) (mul_nonneg (by positivity) hb) ih
    convert step using 1 <;> try rfl
    rw [pow_succ]
    ring

/-- Lemma 8, including its base case. -/
theorem lemma8 (n : ℕ) (hn : 1 ≤ n) : UniformBound n ((0.9607:ℝ)^(n-1)) := by
  have b := iterate (n:=1) (by decide) (b:=1) (by norm_num) first_bound (n-1)
  simpa [show 1+(n-1)=n by omega] using b

end
end LegendreP2.NestedLayers

module

public import LegendreP2.NestedBJSPublished
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

namespace LegendreP2.NestedLayers
open Set Real MeasureTheory Filter

noncomputable section

/-- BJS layers are indexed from one. Odd layers start at 1 and even layers at 2. -/
def start (n : ℕ) : ℝ := if Odd n then 1 else 2

/-- Lower integration limit in (16) and (17), before translating by one. -/
def A (n : ℕ) (s : ℝ) := if Odd n then max 3 s else s

/-- Extend below the paper's domain by tapering to zero. The taper equals one
throughout every argument at which a BJS layer is used in its recursion. -/
private def taper (s : ℝ) := max 0 (min 1 s)

private def tail (f : ℝ → ℝ) (a : ℝ) := ∫ u in Ioi a, f u

@[no_expose] def fn : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => taper s * (max 0 (3 - max 1 s) / max 1 s)
  | n+2, s =>
    let v := max (start (n+2)) s
    taper s * (tail (fn (n+1)) (A (n+2) v-1) / v)

theorem one_le_start (n : ℕ) : 1 ≤ start n := by unfold start; split <;> norm_num

theorem start_iff (n : ℕ) (s : ℝ) :
    start n ≤ s ↔ 1 ≤ s ∧ (n % 2 = 0 → 2 ≤ s) := by
  unfold start
  by_cases h : Odd n
  · have hh := Nat.odd_iff.mp h
    simp [h, show n%2 ≠ 0 by omega]
  · have hh := Nat.odd_iff.not.mp h
    have ev : n%2=0 := by omega
    simp [h, ev]
    exact fun hs => by linarith

private theorem taper_one {s : ℝ} (hs : 1 ≤ s) : taper s = 1 := by simp [taper, min_eq_left hs]
private theorem taper_cont : Continuous taper := by unfold taper; fun_prop
private theorem taper_nonneg (s : ℝ) : 0 ≤ taper s := le_max_left _ _
private theorem A_ge (n : ℕ) (s : ℝ) : s ≤ A n s := by unfold A; split; exact le_max_right _ _; rfl
private theorem A_mono (n : ℕ) : Monotone (A n) := by
  unfold A
  by_cases h : Odd n <;> simp only [h, if_true, if_false]
  · exact fun a b hab => max_le_max_left 3 hab
  · exact fun a b hab => hab
private theorem A_cont (n : ℕ) : Continuous (A n) := by unfold A; split <;> fun_prop

theorem zero_left (n : ℕ) {s : ℝ} (h : s ≤ 0) : fn n s = 0 := by
  have e : taper s = 0 := max_eq_left ((min_le_right 1 s).trans h)
  match n with
  | 0 => rfl
  | 1 => simp [fn, e]
  | n+2 => simp [fn, e]

private theorem tail_zero {f : ℝ → ℝ} {a : ℝ} (h : ∀ u, a < u → f u = 0) :
    tail f a = 0 := by
  unfold tail
  calc
    _ = ∫ _u in Ioi a, (0:ℝ) := setIntegral_congr_fun measurableSet_Ioi h
    _ = 0 := by simp

/-- The right endpoint is included: fₙ(s) vanishes for all s ≥ n+2. -/
theorem zero_right : ∀ (n : ℕ) {s : ℝ}, (n:ℝ)+2 ≤ s → fn n s = 0
  | 0, _, _ => rfl
  | 1, s, h => by
    have hs : 3 ≤ s := by norm_num at h; exact h
    simp [fn, max_eq_right (by linarith : 1 ≤ s), max_eq_left (by linarith : 3-s ≤ 0)]
  | n+2, s, h => by
    have m := le_max_right (start (n+2)) s
    have g := A_ge (n+2) (max (start (n+2)) s)
    have z : tail (fn (n+1)) (A (n+2) (max (start (n+2)) s)-1) = 0 := by
      apply tail_zero
      intro u hu
      apply zero_right (n+1)
      push_cast at h ⊢
      linarith
    simp [fn, z]

theorem compact (n : ℕ) : HasCompactSupport (fn n) := by
  apply HasCompactSupport.intro' (K:=Icc (0:ℝ) (n+2:ℝ)) isCompact_Icc isClosed_Icc
  intro s hs
  by_cases lo : s ≤ 0
  · exact zero_left n lo
  · exact zero_right n (le_of_not_ge (fun hi => hs ⟨(lt_of_not_ge lo).le, hi⟩))

private theorem tail_cont {f : ℝ → ℝ} (hi : Integrable f) : Continuous (tail f) := by
  have he : tail f = fun a => tail f 0 - ∫ u in (0:ℝ)..a, f u := by
    funext a
    have e := intervalIntegral.integral_interval_add_Ioi (f:=f) (a:=0) (b:=a)
      hi.integrableOn hi.integrableOn
    unfold tail
    linarith
  rw [he]
  exact continuous_const.sub (hi.continuous_primitive 0)

theorem continuous_fn : ∀ n : ℕ, Continuous (fn n)
  | 0 => continuous_const
  | 1 => by
    change Continuous (fun s => fn 1 s)
    simp only [fn]
    apply taper_cont.mul
    exact Continuous.div (by fun_prop) (by fun_prop) (fun s => ne_of_gt ((by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)))
  | n+2 => by
    change Continuous (fun s => fn (n+2) s)
    simp only [fn]
    have hi : Integrable (fn (n+1)) := (continuous_fn (n+1)).integrable_of_hasCompactSupport (compact (n+1))
    have cv : Continuous (fun s : ℝ => max (start (n+2)) s) := by fun_prop
    have nz (s : ℝ) : max (start (n+2)) s ≠ 0 := ne_of_gt <|
      (by norm_num : (0:ℝ)<1).trans_le ((one_le_start _).trans (le_max_left _ _))
    exact taper_cont.mul (((tail_cont hi).comp (((A_cont _).comp cv).sub continuous_const)).div cv nz)

theorem integrable (n : ℕ) : Integrable (fn n) :=
  (continuous_fn n).integrable_of_hasCompactSupport (compact n)

theorem shifted_integrable (n : ℕ) (s : ℝ) : IntegrableOn (fun t => fn n (t-1)) (Ioi s) :=
  ((integrable n).comp_sub_right 1).integrableOn

theorem nonneg : ∀ (n : ℕ) (s : ℝ), 0 ≤ fn n s
  | 0, _ => le_rfl
  | 1, s => mul_nonneg (taper_nonneg _) (div_nonneg (le_max_left _ _) ((by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)))
  | n+2, s => by
    apply mul_nonneg (taper_nonneg _)
    apply div_nonneg (integral_nonneg (nonneg (n+1)))
    exact ((by norm_num : (0:ℝ) ≤ 1).trans (one_le_start _)).trans (le_max_left _ _)

theorem one_eq {s : ℝ} (h : 1 ≤ s) : fn 1 s = max 0 (3-s)/s := by
  simp [fn, taper_one h, max_eq_right h]

theorem step_integral {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : start (n+1) ≤ s) :
    s*fn (n+1) s = ∫ u in Ioi (A (n+1) s - 1), fn n u := by
  cases n with
  | zero => omega
  | succ n =>
    have h := (one_le_start _).trans hs
    simp only [fn, max_eq_right hs, taper_one h, one_mul]
    unfold tail
    field_simp [show s ≠ 0 by linarith]

theorem step_shifted {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : start (n+1) ≤ s) :
    s*fn (n+1) s = ∫ t in Ioi (A (n+1) s), fn n (t-1) := by
  rw [step_integral hn hs]
  let a := A (n+1) s
  have shift := (measurePreserving_sub_right (volume : Measure ℝ) 1).setIntegral_preimage_emb
    (measurableEmbedding_subRight (1:ℝ)) (fn n) (Ioi (a-1))
  have dom : (fun t : ℝ => t-1) ⁻¹' Ioi (a-1) = Ioi a := by ext t; simp
  rw [dom] at shift
  exact shift.symm

theorem step_interval {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : start (n+1) ≤ s) :
    s*fn (n+1) s = ∫ u in (A (n+1) s - 1)..(n+2:ℝ), fn n u := by
  have z := tail_zero (fun u (hu : (n+2:ℝ)<u) => zero_right n hu.le)
  unfold tail at z
  have h := intervalIntegral.integral_interval_add_Ioi (f:=fn n)
    (a:=A (n+1) s - 1) (b:=(n+2:ℝ)) (integrable n).integrableOn (integrable n).integrableOn
  rw [step_integral hn hs]
  linarith

theorem antitone (n : ℕ) : AntitoneOn (fn n) (Ici (start n)) := by
  intro a ha b hb hab
  have ap := (one_le_start n).trans ha
  have bp := ap.trans hab
  have a₀ : 0<a := by linarith
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero =>
      rw [one_eq ap, one_eq bp]
      exact (div_le_div_of_nonneg_left (le_max_left _ _) a₀ hab).trans
        (div_le_div_of_nonneg_right (max_le_max_left _ (by linarith)) a₀.le)
    | succ n =>
      have v (s : ℝ) (hs : start (n+2) ≤ s) :=
        step_integral (n:=n+1) (by omega) hs
      have ra := v a ha
      have rb := v b hb
      have sub : Ioi (A (n+2) b-1) ⊆ Ioi (A (n+2) a-1) :=
        Ioi_subset_Ioi (sub_le_sub_right (A_mono _ hab) _)
      have h := setIntegral_mono_set (s:=Ioi (A (n+2) b-1)) (t:=Ioi (A (n+2) a-1))
        (integrable (n+1)).integrableOn
        (Eventually.of_forall (nonneg (n+1))) (Eventually.of_forall sub)
      have bb := mul_le_mul_of_nonneg_right hab (nonneg (n+2) b)
      apply le_of_mul_le_mul_left (a:=a)
      · exact bb.trans ((rb.trans_le h).trans_eq ra.symm)
      · exact a₀

end
end LegendreP2.NestedLayers

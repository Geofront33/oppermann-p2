import OppermannP2.Analytic.WeightedD6Mode
import OppermannP2.Analytic.WeightedAxisNorms
import OppermannP2.Analytic.HalfTentRectangle

/-! Sum completed weighted D6 modes over the Fourier expansion of the half tent. -/
namespace OppermannP2.WeightedD6Fourier

open Finset Real LegendreP2.TentFourier LegendreP2.Bilinear
open WeightedD6Mode WeightedAxisNorms

noncomputable section

theorem bound {n A M N : ℕ} (hn : 1999 ≤ n)
    (hA : A = n ^ 2 ∨ A = n * (n + 1)) (hm : 0 < M) (hn' : 0 < N)
    (P D : Finset ℕ) (w c : ℕ → ℝ)
    (pbox : P ⊆ Ico M (2 * M)) (dbox : D ⊆ Ico N (2 * N))
    {ρ σ η : ℝ} (rho : 0 ≤ ρ) (sigma : 0 ≤ σ) (eta : 0 ≤ η)
    (plo : (∑ p ∈ P, lowSq M p*(w p)^2) ≤ σ*M)
    (phi : (∑ p ∈ P, highSq M p*(w p)^2) ≤ σ*M)
    (dlo : (∑ d ∈ D, lowSq N d*(c d)^2) ≤ η*N)
    (dhi : (∑ d ∈ D, highSq N d*(c d)^2) ≤ η*N)
    (dcount : (D.card : ℝ) ≤ ρ * N) :
    let S := Real.sqrt ((n : ℝ) ^ 2 + 2 * n)
    |halfTentRectangle n A P D w c| ≤
      (Real.sqrt (η * σ) * penalty) *
        (2.55 * (N : ℝ) * M / Real.sqrt N +
          6.60 * Real.sqrt ρ * N * Real.sqrt M * Real.sqrt (Real.sqrt S) +
          27.82 * ρ ^ (1 / 4 : ℝ) * N * M / Real.sqrt (Real.sqrt S)) := by
  classical
  intro S
  let r := halfRadius n
  let center := (A : ℝ) + r
  let phaseWindow := Set.Icc (A : ℝ) ((A : ℝ) + 2 * r)
  let aspect := (M : ℝ) * N / r
  let density := Real.sqrt (η * σ) * penalty
  let a := density * ((N : ℝ) * M / Real.sqrt N)
  let b := density * (Real.sqrt ρ * N * Real.sqrt M)
  let cc := density * (ρ ^ (1 / 4 : ℝ) * N * M)
  let F := fun i : ℕ => fun x : ℝ => (((i + 1 : ℕ) : ℝ) / aspect) * (x / (r : ℝ))
  let major := fun i : ℕ => fun x : ℝ =>
    a + 2 * b * Real.sqrt (Real.sqrt (F i x)) +
      Real.sqrt (512 / 9 : ℝ) * cc / Real.sqrt (Real.sqrt (F i x))
  let f := rectMode P D (fun p => (w p : ℂ)) (fun d => (c d : ℂ)) r center
  have htwo : 2 ≤ n := by omega
  have hr : 0 < r := by dsimp [r, halfRadius]; omega
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hmR : (0 : ℝ) < M := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < N := Nat.cast_pos.mpr hn'
  have aspect_pos : 0 < aspect := div_pos (mul_pos hmR hnR) hrR
  have an : 0 ≤ a := by dsimp [a, density]; unfold penalty; positivity
  have bn : 0 ≤ b := by dsimp [b, density]; unfold penalty; positivity
  have cn : 0 ≤ cc := by dsimp [cc, density]; unfold penalty; positivity
  have window_eq : Set.Icc (center - (r : ℝ)) (center + (r : ℝ)) = phaseWindow := by
    rw [show center - (r : ℝ) = A by dsimp [center]; ring,
      show center + (r : ℝ) = (A : ℝ) + 2 * r by dsimp [center]; ring]
  have x_pos {x : ℝ} (hx : x ∈ phaseWindow) : 0 < x := by
    have na : 0 < A := by rcases hA with rfl | rfl <;> positivity
    exact (Nat.cast_pos.mpr na).trans_le hx.1
  have F_pos (i : ℕ) {x : ℝ} (hx : x ∈ phaseWindow) : 0 < F i x := by
    dsimp [F]
    exact mul_pos (div_pos (by positivity) aspect_pos) (div_pos (x_pos hx) hrR)
  have major_nonneg (i : ℕ) (x : ℝ) : 0 ≤ major i x := by dsimp [major]; positivity
  have major_cont (i : ℕ) : ContinuousOn (major i) phaseWindow := by
    have freq : Continuous (F i) := by
      dsimp [F]
      fun_prop
    have q := Real.continuous_sqrt.comp (Real.continuous_sqrt.comp freq)
    have q_ne x (hx : x ∈ phaseWindow) : Real.sqrt (Real.sqrt (F i x)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (F_pos i hx))).ne'
    exact (continuousOn_const.add (continuousOn_const.mul q.continuousOn)).add
      (continuousOn_const.div q.continuousOn q_ne)
  have choose_max (i : ℕ) : ∃ x ∈ phaseWindow, IsMaxOn (major i) phaseWindow x := by
    apply isCompact_Icc.exists_isMaxOn ?_ (major_cont i)
    exact ⟨(A : ℝ), le_rfl, by have h : (0 : ℝ) ≤ r := hrR.le; linarith⟩
  choose x hx hmax using choose_max
  have pp (p : ℕ) (hp : p ∈ P) : 0 < p := hm.trans_le (mem_Ico.mp (pbox hp)).1
  have dd (d : ℕ) (hd : d ∈ D) : 0 < d := hn'.trans_le (mem_Ico.mp (dbox hd)).1
  have low_norm (D : Finset ℕ) (g : ℕ → ℝ) (K : ℕ) :
      (∑ u ∈ D, ‖(g u:ℂ)*K/u‖^2) = ∑ u ∈ D, lowSq K u*(g u)^2 := by
    apply sum_congr rfl
    intro u hu
    simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,
      lowSq,div_pow,mul_pow,sq_abs]
    ring
  have high_norm (D : Finset ℕ) (g : ℕ → ℝ) (K : ℕ) :
      (∑ u ∈ D, ‖(g u:ℂ)*u/(2*K)‖^2) = ∑ u ∈ D, highSq K u*(g u)^2 := by
    apply sum_congr rfl
    intro u hu
    simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,
      Complex.norm_ofNat,highSq,div_pow,mul_pow,sq_abs]
    ring
  have point (i : ℕ) {k : ℤ} (hk : k ≠ 0) (habs : |(k : ℝ)| = ((i + 1 : ℕ) : ℝ))
      {y : ℝ} (hy : y ∈ phaseWindow)
      (u v : ℕ → ℂ) (pu : (∑ p ∈ P, ‖u p‖^2) ≤ σ*M) (dv : (∑ d ∈ D, ‖v d‖^2) ≤ η*N) :
      ‖rectPhase P D u v k y‖ ≤ major i (x i) := by
    have nonzero : (k : ℝ) * y ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) (x_pos hy).ne'
    have mode := frequency hm hn' P D pbox dbox u v nonzero rho sigma eta pu dv dcount
    have eq_phase : rectPhase P D u v k y =
        ∑ p ∈ P, u p * ∑ d ∈ D, shortRow ((k : ℝ) * y) v p d := by
      unfold rectPhase
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      simp only [shortRow, Nat.cast_mul, mul_div_assoc, mul_assoc]
    have eq_freq : |(k : ℝ) * y| / ((M : ℝ) * N) = F i y := by
      rw [abs_mul, abs_of_pos (x_pos hy), habs]
      dsimp [F, aspect]
      field_simp
    dsimp only at mode
    rw [← eq_phase, eq_freq] at mode
    exact (mode.trans_eq (show _ = major i y by dsimp [major, a, b, cc, density]; ring)).trans
      (hmax i hy)
  have single (i : ℕ) {k : ℤ} (hk : k ≠ 0) (habs : |(k : ℝ)| = ((i + 1 : ℕ) : ℝ)) :
      ‖f k‖ ≤ omega aspect (i + 1 : ℕ) * major i (x i) / 2 := by
    rw [← habs]
    apply combine_modes hrR hmR hnR (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hk))
      (major_nonneg i (x i))
    · apply low_mode_bound hr P D _ _ pp dd hk hmR hnR
      intro y hy
      exact point i hk habs (window_eq ▸ hy) _ _
        (by simpa only [Complex.ofReal_natCast] using (low_norm P w M).le.trans plo)
        (by simpa only [Complex.ofReal_natCast] using (low_norm D c N).le.trans dlo)
    · rw [sq_abs]
      apply high_mode_bound P D _ _ hmR hnR
      intro y hy
      exact point i hk habs (window_eq ▸ hy) _ _
        (by simpa only [Complex.ofReal_natCast] using (high_norm P w M).le.trans phi)
        (by simpa only [Complex.ofReal_natCast] using (high_norm D c N).le.trans dhi)
  have zero : f 0 = 0 := by simp [f, rectMode, halfTentHighMode]
  have cells (i : ℕ) :
      ‖f (i + 1 : ℕ)‖ + ‖f (-(i + 1 : ℕ) : ℤ)‖ ≤ omega aspect (i + 1 : ℕ) * major i (x i) := by
    have pos := single i (k := (i + 1 : ℕ)) (by positivity) (by
      simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (i + 1))])
    have neg := single i (k := (-(i + 1 : ℕ) : ℤ)) (by push_cast; omega) (by
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (i + 1))])
    linarith only [pos, neg]
  have budgets (i : ℕ) : (∑ k ∈ range i, omega aspect (k + 1 : ℕ) * major k (x k)) ≤
      2.55 * a + 6.60 * b * Real.sqrt (Real.sqrt S) +
        27.82 * cc / Real.sqrt (Real.sqrt S) :=
    halfRadius_frequency_budget hn hA aspect_pos an bn cn (range i) x
      (fun k _ => (hx k).1) (fun k _ => (hx k).2)
  have final := signed_sum_le (modes_sum (A := A) htwo P D w c pp dd) zero _ budgets cells
  rw [Complex.norm_real, Real.norm_eq_abs] at final
  exact final.trans_eq (by dsimp [a, b, cc, density]; ring)


end
end OppermannP2.WeightedD6Fourier

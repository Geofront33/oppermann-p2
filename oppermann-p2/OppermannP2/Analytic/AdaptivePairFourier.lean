import OppermannP2.Analytic.WeightedD6Fourier

/-! Transfer a three-term D6 bound for the separated modes to the full
translated triangular window. -/

namespace OppermannP2.AdaptivePairFourier

open Finset Real LegendreP2.TentFourier

noncomputable section

theorem of_modes {n A M N : ℕ} (hn : 1999 ≤ n)
    (hA : A = n^2 ∨ A = n*(n+1)) (hm : 0 < M) (hn' : 0 < N)
    (P D : Finset ℕ) (w c : ℕ → ℝ)
    (pbox : P ⊆ Ico M (2*M)) (dbox : D ⊆ Ico N (2*N))
    {a b cc : ℝ} (an : 0 ≤ a) (bn : 0 ≤ b) (cn : 0 ≤ cc)
    (modes : ∀ {k : ℤ} {y : ℝ}, k ≠ 0 → 0 < y →
      let F := |(k:ℝ)| * y/((M:ℝ)*N)
      let C := a + 2*b*sqrt (sqrt F) + sqrt (512/9:ℝ)*cc/sqrt (sqrt F)
      ‖rectPhase P D (fun p => (w p:ℂ)*M/p) (fun d => (c d:ℂ)*N/d) k y‖ ≤ C ∧
      ‖rectPhase P D (fun p => (w p:ℂ)*p/(2*M)) (fun d => (c d:ℂ)*d/(2*N)) k y‖ ≤ C) :
    let S := sqrt ((n:ℝ)^2+2*n)
    |halfTentRectangle n A P D w c| ≤ 2.55*a+6.60*b*sqrt (sqrt S)+27.82*cc/sqrt (sqrt S) := by
  classical
  intro S
  let r := halfRadius n
  let center := (A : ℝ) + r
  let phaseWindow := Set.Icc (A : ℝ) ((A : ℝ) + 2 * r)
  let aspect := (M : ℝ) * N / r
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
  have point (i : ℕ) {k : ℤ} (hk : k ≠ 0) (habs : |(k : ℝ)| = ((i + 1 : ℕ) : ℝ))
      {y : ℝ} (hy : y ∈ phaseWindow) :
      ‖rectPhase P D (fun p => (w p:ℂ)*M/p) (fun d => (c d:ℂ)*N/d) k y‖ ≤ major i (x i) ∧
      ‖rectPhase P D (fun p => (w p:ℂ)*p/(2*M)) (fun d => (c d:ℂ)*d/(2*N)) k y‖ ≤ major i (x i) := by
    have h := modes hk (x_pos hy)
    have eq_freq : |(k : ℝ)| * y / ((M : ℝ) * N) = F i y := by
      rw [habs]
      dsimp [F, aspect]
      field_simp
    rw [eq_freq] at h
    exact ⟨h.1.trans (hmax i hy),h.2.trans (hmax i hy)⟩
  have single (i : ℕ) {k : ℤ} (hk : k ≠ 0) (habs : |(k : ℝ)| = ((i + 1 : ℕ) : ℝ)) :
      ‖f k‖ ≤ omega aspect (i + 1 : ℕ) * major i (x i) / 2 := by
    rw [← habs]
    apply combine_modes hrR hmR hnR (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hk))
      (major_nonneg i (x i))
    · apply low_mode_bound hr P D _ _ pp dd hk hmR hnR
      intro y hy
      exact (point i hk habs (window_eq ▸ hy)).1
    · rw [sq_abs]
      apply high_mode_bound P D _ _ hmR hnR
      intro y hy
      exact (point i hk habs (window_eq ▸ hy)).2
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
  exact final


end

end OppermannP2.AdaptivePairFourier

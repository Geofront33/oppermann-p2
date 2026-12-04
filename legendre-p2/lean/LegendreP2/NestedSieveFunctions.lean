module

public import LegendreP2.NestedBJS

@[expose] public section

namespace LegendreP2.NestedBJS
open Set NestedAssembly
noncomputable section

/-- Properties of the standard linear sieve functions used here. The
initial data and delay equations are BJS (8), imposed on the open interval
s>2 to avoid the one-sided derivative issue for f at 2. F≥1 and F antitone
on [1,∞) follow from (13), the nonnegative fₙ in (15)–(17), and their
monotonicity recorded before (21). No parity formula for f is assumed. -/
structure SieveFunctions (F f : ℝ → ℝ) : Prop where
  upper_initial : ∀ s, 0<s → s≤2 → F s=c₀/s
  lower_initial : ∀ s, 0<s → s≤2 → f s=0
  upper_cont : ContinuousOn (fun s => s*F s) (Ioi 0)
  lower_cont : ContinuousOn (fun s => s*f s) (Ioi 0)
  upper_delay : ∀ s, 2<s → HasDerivAt (fun t => t*F t) (f (s-1)) s
  lower_delay : ∀ s, 2<s → HasDerivAt (fun t => t*f t) (F (s-1)) s
  upper_one : ∀ s, 1≤s → 1≤F s
  upper_antitone : AntitoneOn F (Ici 1)

private theorem compare_ends {a b : ℝ} (hab : a≤b) (v w dv dw : ℝ → ℝ)
    (cv : ContinuousOn v (Icc a b)) (cw : ContinuousOn w (Icc a b))
    (hv : ∀ x∈Ioo a b, HasDerivAt v (dv x) x) (hw : ∀ x∈Ioo a b, HasDerivAt w (dw x) x)
    (der : ∀ x∈Ioo a b, dw x≤dv x) : v a-w a≤v b-w b := by
  apply (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (f':=fun x => dv x-dw x) (cv.sub cw) _ _)
    ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  · rw [interior_Icc]; exact fun x h => ((hv x h).sub (hw x h)).hasDerivWithinAt
  · rw [interior_Icc]; exact fun x h => sub_nonneg.mpr (der x h)

private theorem pos_range {a b : ℝ} (ha : 0<a) : Icc a b ⊆ Ioi 0 := fun _ h => ha.trans_le h.1

private theorem lower_nonnegative {F f : ℝ → ℝ} (h : SieveFunctions F f) {s : ℝ} (hs : 0<s) : 0≤f s := by
  by_cases low : s≤2
  · rw [h.lower_initial _ hs low]
  have ge : 2≤s := (lt_of_not_ge low).le
  have bound := compare_ends ge (fun x => x*f x) (fun _ => 0) (fun x => F (x-1)) (fun _ => 0)
    (h.lower_cont.mono (pos_range (by norm_num))) continuousOn_const
    (fun x hx => h.lower_delay _ hx.1) (fun x _ => hasDerivAt_const x 0)
    (fun x hx => zero_le_one.trans (h.upper_one _ (by linarith only [hx.1])))
  rw [h.lower_initial 2 (by norm_num) le_rfl] at bound
  exact nonneg_of_mul_nonneg_right (by linarith only [bound] : 0≤s*f s) hs

private theorem sf_upper {F f : ℝ → ℝ} (h : SieveFunctions F f) {s : ℝ} (hs : 2≤s) : s*f s≤c₀*(s-2) := by
  have bound := compare_ends hs (fun x => c₀*(x-2)) (fun x => x*f x) (fun _ => c₀) (fun x => F (x-1))
    (by fun_prop) (h.lower_cont.mono (pos_range (by norm_num)))
    (fun x _ => by simpa using (((hasDerivAt_id x).sub_const 2).const_mul c₀)) (fun x hx => h.lower_delay _ hx.1)
    (fun x hx => (h.upper_antitone (show 1∈Ici (1:ℝ) by simp) (by change 1≤x-1; linarith only [hx.1])
      (by linarith only [hx.1])).trans_eq (by rw [h.upper_initial 1 (by norm_num) (by norm_num)]; ring))
  rw [h.lower_initial 2 (by norm_num) le_rfl] at bound; linarith

private theorem upper_small {F f : ℝ → ℝ} (h : SieveFunctions F f) {s : ℝ} (hp : 0<s) (hs : s≤3) : s*F s=c₀ := by
  by_cases lo : s≤2
  · rw [h.upper_initial _ hp lo]; field_simp
  have sp : 2≤s := (lt_of_not_ge lo).le
  have cd : ∀ x∈Ioo 2 s, HasDerivAt (fun x => x*F x) 0 x := by
    intro x hx; have hd := h.upper_delay _ hx.1
    rwa [h.lower_initial _ (by linarith only [hx.1]) (by linarith only [hx.2,hs])] at hd
  have start := h.upper_initial 2 (by norm_num) le_rfl
  have low := compare_ends sp (fun x => x*F x) (fun _ => 0) _ (fun _ => 0)
    (h.upper_cont.mono (pos_range (by norm_num))) continuousOn_const cd (fun x _ => hasDerivAt_const x 0) (by simp)
  have high := compare_ends sp (fun _ => 0) (fun x => x*F x) (fun _ => 0) _
    continuousOn_const (h.upper_cont.mono (pos_range (by norm_num))) (fun x _ => hasDerivAt_const x 0) cd (by simp)
  linarith

private theorem sF_lower {F f : ℝ → ℝ} (h : SieveFunctions F f) {s : ℝ} (hs : 1≤s) : c₀≤s*F s := by
  by_cases lo : s≤2
  · exact (upper_small h (by linarith) (by linarith)).ge
  have bound := compare_ends (lt_of_not_ge lo).le (fun x => x*F x) (fun _ => 0) _ (fun _ => 0)
    (h.upper_cont.mono (pos_range (by norm_num))) continuousOn_const
    (fun x hx => h.upper_delay _ hx.1) (fun x _ => hasDerivAt_const x 0)
    (fun x hx => lower_nonnegative h (by linarith only [hx.1]))
  have at2 := upper_small h (s:=2) (by norm_num) (by norm_num); linarith

/-- The f-envelope in the manuscript, deduced by derivative comparison. -/
theorem lower_envelope {F f : ℝ → ℝ} (h : SieveFunctions F f) {s : ℝ} (hs : 2≤s) : lowerFunction s≤f s := by
  have bound := compare_ends hs (fun x => x*f x) (fun x => c₀*Real.log (x-1))
    (fun x => F (x-1)) (fun x => c₀/(x-1)) (h.lower_cont.mono (pos_range (by norm_num)))
    (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).log (fun x hx => by dsimp; linarith only [hx.1])))
    (fun x hx => h.lower_delay _ hx.1)
    (fun x hx => by simpa [id_eq,div_eq_mul_inv] using ((((hasDerivAt_id x).sub_const 1).log (by dsimp; linarith only [hx.1])).const_mul c₀))
    (fun x hx => (div_le_iff₀ (by linarith only [hx.1])).mpr (by rw [mul_comm]; exact sF_lower h (by linarith only [hx.1])))
  rw [h.lower_initial 2 (by norm_num) le_rfl] at bound; norm_num at bound
  exact (div_le_iff₀ (by linarith)).mpr (by linarith only [bound])

/-- The F-envelope needed above and below the split s=3.5. -/
theorem upper_envelope {F f : ℝ → ℝ} (h : SieveFunctions F f) {s : ℝ} (hs : 1≤s) : F s ≤ upperFunction s := by
  have three := upper_small h (s:=3) (by norm_num) le_rfl
  have hp : 0<s := by linarith
  unfold upperFunction
  split_ifs with large
  · have decr := h.upper_antitone (show 3∈Ici (1:ℝ) by norm_num) hs (by linarith : 3≤s)
    linarith
  by_cases small : s≤3
  · rw [max_eq_left (by linarith : s-3≤0)]
    have hh := upper_small h hp small
    apply (le_div_iff₀ hp).mpr; nlinarith only [hh]
  have bound := compare_ends (lt_of_not_ge small).le (fun x => c₀*(1+(x-3)^2/4)) (fun x => x*F x)
    (fun x => c₀*(x-3)/2) (fun x => f (x-1)) (by fun_prop) (h.upper_cont.mono (pos_range (by norm_num)))
    (fun x _ => by
      convert (show HasDerivAt (fun x : ℝ => c₀*(1+(x-3)^2/4)) _ x from
        (((((hasDerivAt_id x).sub_const 3).pow 2).div_const 4).const_add 1).const_mul _) using 1
      simp only [id_eq]; ring)
    (fun x hx => h.upper_delay _ (by linarith only [hx.1]))
    (fun x hx => by
      have hh := sf_upper h (s:=x-1) (by linarith only [hx.1])
      have non := lower_nonnegative h (s:=x-1) (by linarith only [hx.1]); nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hx.1.le) non])
  rw [max_eq_right (by linarith : 0≤s-3)]
  apply (le_div_iff₀ hp).mpr
  nlinarith only [bound,three]

/-- Simultaneously putting the odd series into the formulas for F and f
would contradict the initial data at 2. Equation (14) of arXiv v6 prints
`odd`, although the lower expansion in the proof of Proposition 13 is even. -/
theorem odd_in_both_formulas_inconsistent (S : ℝ) (upper : c₀/2=1+S) (lower : 0=1-S) : False := by
  have c : c₀<3.563 := NestedModel.gamma_upper
  linarith

end
end LegendreP2.NestedBJS

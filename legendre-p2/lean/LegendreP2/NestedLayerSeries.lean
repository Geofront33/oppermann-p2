module

public import LegendreP2.NestedActualComponents
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

namespace LegendreP2.NestedLayers
open Set Real MeasureTheory Filter NestedBJS
open scoped Topology
noncomputable section

/-- Sum of the layers m,m+2,m+4,… on their common domain. -/
def series (m : ℕ) (s : ℝ) := ∑' j : ℕ, fn (2*j+m) s
def upper (s : ℝ) := 1 + series 1 s
def lower (s : ℝ) := 1 - series 2 s

private abbrev r : ℝ := 0.9607

private theorem start_parity (m j : ℕ) : start (2*j+m) = start m := by
  have h : Odd (2*j+m) ↔ Odd m := by rw [Nat.odd_iff, Nat.odd_iff]; omega
  simp [start, h]

private theorem h7_le (s : ℝ) : h7 s ≤ exp (-2) := by
  unfold h7
  split_ifs with h₂ h₃
  · rfl
  · exact exp_le_exp.mpr (by linarith)
  · have sp : 0 < s := by linarith
    exact (mul_le_of_le_one_left (exp_pos _).le ((div_le_one sp).mpr (by linarith))).trans
      (exp_le_exp.mpr (by linarith))

private theorem layer_major {m : ℕ} (hm : 1≤m) (j : ℕ) {s : ℝ} (hs : start m ≤ s) :
    fn (2*j+m) s ≤ (2*exp 2*h7 s)*r^j := by
  have hn : 1≤2*j+m := by omega
  have val := lemma8 (2*j+m) hn s (by rwa [start_parity])
  have pw : r^(2*j+m-1) ≤ r^j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have up := mul_le_mul_of_nonneg_left pw (show 0 ≤ 2*exp 2*h7 s from
    mul_nonneg (by positivity) (h7_pos _).le)
  exact val.trans ((show 2*exp 2*r^(2*j+m-1)*h7 s = 2*exp 2*h7 s*r^(2*j+m-1) by ring).le.trans up)

private theorem norm_major {m : ℕ} (hm : 1≤m) (j : ℕ) {s : ℝ} (hs : start m ≤ s) :
    ‖fn (2*j+m) s‖ ≤ 2*r^j := by
  rw [Real.norm_eq_abs, abs_of_nonneg (nonneg _ _)]
  have hk : (2:ℝ)*exp 2*h7 s ≤ 2 := by
    have one : exp 2*exp (-2)=1 := by rw [←exp_add]; norm_num
    calc
      _ ≤ 2*exp 2*exp (-2) := mul_le_mul_of_nonneg_left (h7_le _) (by positivity)
      _ = _ := by rw [mul_assoc,one,mul_one]
  exact (layer_major hm j hs).trans (mul_le_mul_of_nonneg_right hk (by positivity))

private theorem geo : Summable (fun j : ℕ => r^j) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)
private theorem cap_summable : Summable (fun j : ℕ => 2*r^j) := geo.mul_left 2

theorem abs_summable {m : ℕ} (hm : 1≤m) {s : ℝ} (hs : start m ≤ s) :
    Summable (fun j : ℕ => ‖fn (2*j+m) s‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => norm_major hm j hs) cap_summable

theorem series_cont {m : ℕ} (hm : 1≤m) : ContinuousOn (series m) (Ici (start m)) :=
  continuousOn_tsum (fun j => (continuous_fn (2*j+m)).continuousOn) cap_summable
    (fun j _ hs => norm_major hm j hs)

theorem series_nonneg (m : ℕ) (s : ℝ) : 0 ≤ series m s := tsum_nonneg (fun _ => nonneg _ _)

theorem series_le {m : ℕ} (hm : 1≤m) {s : ℝ} (hs : start m ≤ s) :
    series m s ≤ (2*exp 2*h7 s)*(1-(0.9607 : ℝ))⁻¹ := by
  have cap := Summable.tsum_le_tsum (fun j => layer_major hm j hs)
    (abs_summable hm hs).of_norm (geo.mul_left (2*exp 2*h7 s))
  simpa only [series, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0≤r)
    (by norm_num : r<1)] using cap

theorem layerFunctions : LayerFunctions upper lower fn where
  first := fun _ hs => one_eq_fOne hs
  odd := by
    intro s hs
    have h := ((abs_summable (m:=1) (by decide) (s:=s) (by norm_num [start, Nat.odd_iff] at *; assumption)).of_norm).hasSum
    simpa [upper, series] using h
  even := by
    intro s hs
    have h := ((abs_summable (m:=2) (by decide) (s:=s) (by norm_num [start, Nat.odd_iff] at *; assumption)).of_norm).hasSum
    simpa [lower, series] using h
  nonnegative := fun n s _ _ _ => nonneg n s

private theorem above_step {n : ℕ} {s : ℝ} (h : start n+1 < s) :
    start (n+1) ≤ s ∧ A (n+1) s = s := by
  by_cases ho : Odd n
  · have hn := Nat.odd_add_one.not.mpr (not_not.mpr ho)
    simp only [start, A, if_pos ho, if_neg hn] at h ⊢
    exact ⟨by linarith, trivial⟩
  · have hn := Nat.odd_add_one.mpr ho
    simp only [start, A, if_neg ho, if_pos hn] at h ⊢
    exact ⟨by linarith, max_eq_right (by linarith)⟩

theorem term_deriv {n : ℕ} (hn : 1≤n) {s : ℝ} (hs : start n+1 < s) :
    HasDerivAt (fun x => x*fn (n+1) x) (-fn n (s-1)) s := by
  have h := intervalIntegral.integral_hasDerivAt_left (b:=(n+2:ℝ)) (a:=s-1)
    (integrable n).intervalIntegrable (continuous_fn n).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_fn n).continuousAt
  have der := h.comp s ((hasDerivAt_id s).sub_const 1)
  rw [mul_one] at der
  apply der.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with x hx
  rcases above_step hx with ⟨hv,ha⟩
  change x*fn (n+1) x = ∫ u in (x-1)..(n+2:ℝ), fn n u
  simpa only [ha] using step_interval hn hv

theorem series_deriv {m : ℕ} (hm : 1≤m) {s : ℝ} (hs : start m+1<s) :
    HasDerivAt (fun x => x*series (m+1) x) (-series m (s-1)) s := by
  have pt (j : ℕ) (y : ℝ) (hy : y∈Ioi (start m+1)) :
      HasDerivAt (fun x => x*fn (2*j+(m+1)) x) (-fn (2*j+m) (y-1)) y := by
    exact term_deriv (n:=2*j+m) (by omega) (by rw [start_parity]; exact hy)
  have gd (j : ℕ) (y : ℝ) (hy : y∈Ioi (start m+1)) :
      ‖-fn (2*j+m) (y-1)‖ ≤ 2*r^j := by
    rw [norm_neg]
    exact norm_major hm j (by linarith [hy.out])
  have sm := (above_step hs).1
  have init := ((abs_summable (m:=m+1) (by omega) (s:=s) sm).of_norm).mul_left s
  have h := hasDerivAt_tsum_of_isPreconnected cap_summable isOpen_Ioi isPreconnected_Ioi
    pt gd (hy₀:=hs) init hs
  simpa only [series, tsum_mul_left, tsum_neg] using h

theorem lower_deriv {s : ℝ} (hs : 2<s) :
    HasDerivAt (fun x => x*lower x) (upper (s-1)) s := by
  have h := series_deriv (m:=1) (by decide) (s:=s) (by norm_num [start, Nat.odd_iff] at *; assumption)
  apply (((hasDerivAt_id s).sub h).congr_of_eventuallyEq ?_).congr_deriv
  · simp [upper]
  · filter_upwards with x
    change x*lower x = x-x*series 2 x
    rw [lower]; ring

private theorem upper_split {s : ℝ} (hs : 1≤s) :
    upper s = 1+fn 1 s + series 3 s := by
  have h := (abs_summable (m:=1) (by decide) (s:=s) (by norm_num [start, Nat.odd_iff] at *; assumption)).of_norm
  have e := h.tsum_eq_zero_add
  simp only [Nat.mul_zero, zero_add] at e
  rw [upper,series, e]
  simp only [←add_assoc]
  congr 2

theorem upper_deriv {s : ℝ} (hs : 3<s) :
    HasDerivAt (fun x => x*upper x) (lower (s-1)) s := by
  have h := series_deriv (m:=2) (by decide) (s:=s) (by norm_num [start, Nat.odd_iff] at *; assumption)
  have d := (hasDerivAt_id s).add h
  apply (d.congr_of_eventuallyEq (f₁:=fun x => x*upper x) ?_).congr_deriv
  · simp [lower,sub_eq_add_neg]
  · filter_upwards [lt_mem_nhds hs] with x hx
    rw [upper_split (by linarith), zero_right 1 (by norm_num; linarith)]
    simp; ring

private theorem odd_plateau (j : ℕ) {s : ℝ} (h1 : 1≤s) (h3 : s≤3) :
    s*fn (2*j+3) s = 2*fn (2*j+3) 2 := by
  let n := 2*j+2
  have ho : Odd (n+1) := by rw [Nat.odd_iff]; dsimp [n]; omega
  have h (x : ℝ) (lo : 1≤x) (hi : x≤3) :
      x*fn (n+1) x = ∫ u in Ioi (3-1:ℝ), fn n u := by
    simpa only [A, if_pos ho, max_eq_left hi] using
      (step_integral (n:=n) (by dsimp [n]; omega)
        (show start (n+1)≤x by simpa only [start, if_pos ho] using lo))
  exact (h s h1 h3).trans (h 2 (by norm_num) (by norm_num)).symm

/-- s F(s) is constant on the whole interval [1,3], including both endpoints. -/
theorem upper_plateau {s : ℝ} (h1 : 1≤s) (h3 : s≤3) : s*upper s = 2*upper 2 := by
  have rem : s*series 3 s = 2*series 3 2 := by
    unfold series
    rw [←tsum_mul_left, ←tsum_mul_left]
    exact tsum_congr (fun j => odd_plateau j h1 h3)
  rw [upper_split h1, upper_split (show (1:ℝ)≤2 by norm_num)]
  rw [one_eq h1, one_eq (by norm_num : (1:ℝ)≤2), max_eq_right (by linarith : 0≤3-s)]
  have nz : s≠0 := by linarith
  field_simp [nz] at *
  norm_num at *
  linarith only [rem]

/-- Decay of the signed difference on the common domain, in the scale used
by the normalization invariant. The constant only uses the geometric majorant. -/
theorem difference_decay {s : ℝ} (hs : 3≤s) :
    ‖s*(upper s-lower s)‖ ≤ (12*exp 2*(1-(0.9607 : ℝ))⁻¹)*exp (-s) := by
  have h1 := series_le (m:=1) (by decide) (s:=s) (by norm_num [start]; linarith)
  have h2 := series_le (m:=2) (by decide) (s:=s) (by norm_num [start]; linarith)
  have e : s*h7 s = 3*exp (-s) := by
    unfold h7
    rw [if_neg (by linarith : ¬s≤2)]
    split_ifs with c
    · obtain rfl : s=3 := by linarith
      rfl
    · have sp : s≠0 := by linarith
      field_simp
  have lim := add_le_add h1 h2
  have sc := mul_le_mul_of_nonneg_left lim (by linarith : 0≤s)
  have hpos : 0 ≤ upper s-lower s := by
    unfold upper lower; linarith only [series_nonneg 1 s, series_nonneg 2 s]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hpos)]
  unfold upper lower
  have eqn := congrArg (fun t : ℝ => 4*exp 2*(1-r)⁻¹*t) e
  linarith only [sc,eqn]

end
end LegendreP2.NestedLayers

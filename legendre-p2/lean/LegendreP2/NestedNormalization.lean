module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic

@[expose] public section

namespace LegendreP2.NestedNormalization
open MeasureTheory Set Filter Topology
noncomputable section

private theorem same_ends (P : ℝ→ℝ) {a b:ℝ} (ab : a≤b) (c : ContinuousOn P (Icc a b))
    (d : ∀ x∈Ioo a b, HasDerivAt P 0 x) : P a=P b := by
  rcases ab.eq_or_lt with h|h
  · rw [h]
  · obtain ⟨x,hx,slope⟩:=exists_hasDerivAt_eq_slope P (fun _=>0) h c d
    have eq:= (div_eq_zero_iff.mp slope.symm).resolve_right (sub_ne_zero.mpr h.ne')
    linarith

/-- The Dickman delay identity has a conserved quantity on [3,∞).
Its value at 2 is G(2)−A. Integrability and decay at infinity force
this defect to vanish, although G may jump at its extension from the left. -/
theorem endpoint {G : ℝ→ℝ} {A : ℝ} (cont : ContinuousOn G (Ici 2))
    (low : ∀ s,2<s → s<3 → HasDerivAt G (-A/(s-1)) s)
    (high : ∀ s,3<s → HasDerivAt G (-(G (s-1))/(s-1)) s)
    (int : IntegrableOn G (Ioi 2))
    (decay : Tendsto (fun s=>(s-1)*G s) atTop (𝓝 0)) : G 2=A := by
  let g (s:ℝ):=G (max 2 s)
  have cg : Continuous g := cont.comp_continuous (by fun_prop : Continuous fun s:ℝ=>max 2 s) (fun x=>show (2:ℝ)≤max 2 x from le_max_left ..)
  have ge {s:ℝ} (h : 2≤s) : g s=G s := by simp [g,max_eq_right h]
  have near {s:ℝ} (h : 2<s) : g=ᶠ[𝓝 s]G := by
    filter_upwards [lt_mem_nhds h] with t ht using ge ht.le
  have ig : IntegrableOn g (Ioi 2) := int.congr (by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (2:ℝ)))] with x hx using (ge hx.le).symm)
  let P (s:ℝ):=∫ t in (2:ℝ)..s,g t
  have dp (s:ℝ) : HasDerivAt P (g s) s := intervalIntegral.integral_hasDerivAt_right
    (cg.intervalIntegrable _ _) cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  have cp : Continuous P := continuous_iff_continuousAt.mpr (fun s=>(dp s).continuousAt)
  have at2 : P 2=0 := by simp [P]
  let J (s:ℝ):=(s-1)*g s-P s+P (s-1)
  let B (s:ℝ):=(s-1)*g s-(3-s)*A-P s
  have cb : Continuous B := by dsimp only [B]; fun_prop
  have cj : Continuous J := by dsimp only [J]; fun_prop
  have lowEnds:=same_ends B (by norm_num : (2:ℝ)≤3) cb.continuousOn (fun x hx=>by
    have dx := (low x hx.1 hx.2).congr_of_eventuallyEq (near hx.1)
    have deriv := ((((hasDerivAt_id x).sub_const 1).mul dx).sub (((hasDerivAt_const x (3:ℝ)).sub (hasDerivAt_id x)).mul_const A)).sub (dp x)
    convert deriv using 1 <;> try rfl
    dsimp; field_simp [show x-1≠0 by linarith [hx.1]]; ring)
  have upper (s : ℝ) (hs : 3≤s) := same_ends J hs cj.continuousOn (fun x hx=>by
    have x2 : 2<x := by linarith [hx.1]
    have dx := (high x hx.1).congr_of_eventuallyEq (near x2)
    have deriv := ((((hasDerivAt_id x).sub_const 1).mul dx).sub (dp x)).add ((dp (x-1)).comp x ((hasDerivAt_id x).sub_const 1))
    convert deriv using 1 <;> try rfl
    dsimp; rw [ge (by linarith [hx.1] : 2≤x-1)]; field_simp [show x-1≠0 by linarith]; ring)
  let L:=∫ x in Ioi (2:ℝ),g x
  have pLim : Tendsto P atTop (𝓝 L) := intervalIntegral_tendsto_integral_Ioi 2 ig tendsto_id
  have p₁ : Tendsto (fun s => P (s-1)) atTop (𝓝 L) :=
    pLim.comp (by simpa [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id))
  have scaled : Tendsto (fun s=>(s-1)*g s) atTop (𝓝 0) := decay.congr' (by
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx using congrArg (fun w=>(x-1)*w) (ge hx).symm)
  have jLim : Tendsto J atTop (𝓝 0) := by simpa [J] using (scaled.sub pLim).add p₁
  have J0 : J 3=0 := tendsto_nhds_unique ((tendsto_const_nhds (x:=J 3)).congr' (by
    filter_upwards [eventually_ge_atTop (3:ℝ)] with s hs using upper s hs)) jLim
  have b3 : B 3=J 3 := by norm_num [B,J,at2]
  have b2 : B 2=G 2-A := by norm_num [B,at2,ge le_rfl]
  linarith

/-- Applied to the two parity sums, the conserved quantity fixes their
lower endpoint f(2)=0. No evaluation of the constant upper initial value
A or use of the Euler–Mascheroni constant is required. -/
theorem lower_two_of_delay {F f : ℝ→ℝ} {A : ℝ}
    (initial : ∀ s,1≤s → s≤3 → s*F s=A)
    (upper_cont : ContinuousOn (fun s=>s*F s) (Ici 2))
    (lower_cont : ContinuousOn (fun s=>s*f s) (Ici 2))
    (du : ∀ s,3<s → HasDerivAt (fun t=>t*F t) (f (s-1)) s)
    (dl : ∀ s,2<s → HasDerivAt (fun t=>t*f t) (F (s-1)) s)
    (int : IntegrableOn (fun s=>s*(F s-f s)) (Ioi 2))
    (decay : Tendsto (fun s=>(s-1)*(s*(F s-f s))) atTop (𝓝 0)) : f 2=0 := by
  let G (s:ℝ):=s*(F s-f s)
  have eqn : G=(fun s=>s*F s)-(fun s=>s*f s) := by funext x; dsimp [G]; ring
  have cont : ContinuousOn G (Ici 2) := eqn ▸ upper_cont.sub lower_cont
  have zero {s:ℝ} (h2 : 2<s) (h3 : s<3) : HasDerivAt (fun t=>t*F t) 0 s := by
    apply (hasDerivAt_const s A).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h2,gt_mem_nhds h3] with x hx hy using initial x (by linarith) hy.le
  have init:=endpoint (G:=G) (A:=A) cont (fun s hs s3=>by
    rw [eqn]
    have at1:=initial (s-1) (by linarith) (by linarith)
    convert (zero hs s3).sub (dl s hs) using 1 <;> try rfl
    field_simp [show s-1≠0 by linarith]; linarith)
    (fun s hs=>by
      rw [eqn]
      convert (du s hs).sub (dl s (by linarith)) using 1 <;> try rfl
      simp only [Pi.sub_apply]
      field_simp [show s-1≠0 by linarith]; ring) int decay
  dsimp [G] at init; linarith [initial 2 (by norm_num) (by norm_num)]

end
end LegendreP2.NestedNormalization

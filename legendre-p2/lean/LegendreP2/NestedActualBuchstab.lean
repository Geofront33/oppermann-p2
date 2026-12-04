module

public import LegendreP2.NestedOrdinarySystem
public import LegendreP2.NestedLowerTwo

@[expose] public section

namespace LegendreP2.NestedLayers
open Set Real MeasureTheory Filter NestedBJS NestedDamping
open scoped Topology
noncomputable section

/-- The Buchstab function obtained from the two actual sieve layer series. -/
def omega (s : ℝ) := (ordinaryUpper s + ordinaryLower s)/initialMass

theorem omega_measurable : Measurable omega :=
  ((numerator_cont.measurable.div measurable_id).add ordinaryLower_cont.measurable).div_const _

theorem omega_cont : ContinuousOn omega (Ioi 0) :=
  (ordinaryUpper_cont.add ordinaryLower_cont.continuousOn).div_const _

theorem omega_initial {s : ℝ} (h1 : 1≤s) (h2 : s≤2) : s*omega s = 1 := by
  rw [omega, ordinaryUpper_initial (by linarith) (by linarith), ordinaryLower_initial lower_two h2,
    add_zero]
  field_simp [initialMass_pos.ne', show s≠0 by linarith]

private theorem sLower_increases : MonotoneOn (fun s : ℝ => s*ordinaryLower s) (Ici 2) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 2)
    (f':=fun s=>ordinaryUpper (s-1)) (continuous_id.mul ordinaryLower_cont).continuousOn
  · rw [interior_Ici]
    exact fun x hx => (ordinaryLower_deriv hx).hasDerivWithinAt
  · rw [interior_Ici]
    intro s hs
    rw [ordinaryUpper_eq (by linarith [hs.out])]
    linarith only [upper_one (s-1)]

theorem omega_bound (s : ℝ) (hs : 1≤s) : 0≤omega s ∧ omega s ≤ (upper 1+1)/initialMass := by
  have ln : 0≤ordinaryLower s := by
    by_cases h : s≤2
    · rw [ordinaryLower_initial lower_two h]
    · have b := sLower_increases (self_mem_Ici : (2:ℝ)∈Ici 2)
        (mem_Ici.mpr (le_of_not_ge h)) (le_of_not_ge h)
      change 2*ordinaryLower 2 ≤ s*ordinaryLower s at b
      rw [ordinaryLower_initial lower_two le_rfl, mul_zero] at b
      exact nonneg_of_mul_nonneg_right b (by linarith : 0<s)
  have lup : ordinaryLower s ≤ 1 := by
    unfold ordinaryLower lower
    linarith only [series_nonneg 2 (max 2 s)]
  unfold omega
  rw [ordinaryUpper_eq hs]
  constructor
  · apply div_nonneg _ initialMass_pos.le
    linarith only [ln,upper_one s]
  · exact div_le_div_of_nonneg_right (add_le_add (upper_antitone self_mem_Ici hs hs) lup)
      initialMass_pos.le

theorem omega_deriv {s : ℝ} (hs : 2<s) :
    HasDerivAt (fun t => t*omega t) (omega (s-1)) s := by
  have h := ((ordinaryUpper_deriv lower_two hs).add (ordinaryLower_deriv hs)).div_const initialMass
  apply (h.congr_of_eventuallyEq ?_).congr_deriv
  · unfold omega; ring
  · filter_upwards with t
    dsimp [omega]; ring

theorem omega_equation (s : ℝ) (hs : 1≤s) :
    s*omega s = 1 + ∫ u in Icc 1 (s-1), omega u := by
  by_cases h : s≤2
  · rw [omega_initial hs h, integral_Icc_eq_integral_Ioc,
      Ioc_eq_empty_of_le (by linarith : s-1 ≤ 1)]
    simp
  · have s2 : 2≤s := le_of_not_ge h
    have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s2
      (f:=fun t : ℝ => t*omega t) (f':=fun t : ℝ => omega (t-1))
      (continuousOn_id.mul <| omega_cont.mono (fun t ht => mem_Ioi.mpr (by linarith [ht.1])))
      (fun t ht => omega_deriv ht.1)
      (ContinuousOn.intervalIntegrable_of_Icc s2 <| omega_cont.comp (continuous_id.sub continuous_const).continuousOn
        (fun t ht => mem_Ioi.mpr (by linarith [ht.1])))
    rw [intervalIntegral.integral_comp_sub_right, omega_initial (by norm_num : (1:ℝ)≤2) le_rfl] at eqn
    norm_num at eqn
    rw [integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le (by linarith : (1:ℝ)≤s-1)]
    linarith

theorem omega_error {s : ℝ} (hs : 2≤s) :
    ‖omega s-2/initialMass‖ ≤ ((4*exp 2)*(1-(0.9607:ℝ))⁻¹/initialMass)*h7 s := by
  have a := series_le (m:=1) (by decide) (s:=s) (by norm_num [start, Nat.odd_iff]; linarith)
  have b := series_le (m:=2) (by decide) (s:=s) (by norm_num [start, Nat.odd_iff]; exact hs)
  rw [Real.norm_eq_abs, omega, ordinaryUpper_eq (by linarith), ordinaryLower_eq hs,
    ←sub_div, upper, lower]
  have eq : 1 + series 1 s + (1 - series 2 s) - 2 = series 1 s - series 2 s := by ring
  rw [eq, abs_div, abs_of_pos initialMass_pos]
  have val := abs_sub (series 1 s) (series 2 s)
  rw [abs_of_nonneg (series_nonneg _ _), abs_of_nonneg (series_nonneg _ _)] at val
  calc
    _ ≤ (series 1 s+series 2 s)/initialMass :=
      div_le_div_of_nonneg_right val initialMass_pos.le
    _ ≤ ((2*exp 2*h7 s)*(1-0.9607)⁻¹+(2*exp 2*h7 s)*(1-0.9607)⁻¹)/initialMass :=
      div_le_div_of_nonneg_right (add_le_add a b) initialMass_pos.le
    _ = _ := by ring

theorem omega_integrable_error : IntegrableOn (fun s => omega s-2/initialMass) (Ioi 1) := by
  have ic : IntegrableOn (fun s => omega s-2/initialMass) (Ioc 1 2) :=
    ((omega_cont.sub continuousOn_const).mono
      (fun t (ht:t∈Icc (1:ℝ) 2) => mem_Ioi.mpr (by linarith [ht.1]))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  have hi : IntegrableOn (fun s => omega s-2/initialMass) (Ioi 2) := by
    apply ((h_integrable 2).const_mul ((4*exp 2)*(1-(0.9607:ℝ))⁻¹/initialMass)).mono'
      (omega_measurable.sub measurable_const).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (2:ℝ)))] with s hs
    exact omega_error hs.out.le
  simpa only [Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ)≤2)] using ic.union hi

end
end LegendreP2.NestedLayers

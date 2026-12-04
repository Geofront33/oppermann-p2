module

public import LegendreP2.NestedLayerSeries

@[expose] public section

namespace LegendreP2.NestedLayers
open Set Real MeasureTheory Filter NestedBJS NestedAssembly
open scoped Topology
noncomputable section

/-- Normalizing constant determined by the actual convergent odd-layer series. -/
def initialMass : ℝ := 2*upper 2
theorem upper_one (s : ℝ) : 1 ≤ upper s := le_add_of_nonneg_right (series_nonneg _ _)
theorem initialMass_pos : 0 < initialMass := by unfold initialMass; linarith [upper_one 2]

theorem upper_cont : ContinuousOn upper (Ici 1) := by
  apply continuousOn_const.add
  simpa [start, Nat.odd_iff] using series_cont (m:=1) (by decide)
theorem lower_cont : ContinuousOn lower (Ici 2) := by
  apply continuousOn_const.sub
  simpa [start, Nat.odd_iff] using series_cont (m:=2) (by decide)

theorem upper_antitone : AntitoneOn upper (Ici 1) := by
  intro a ha b hb hab
  have bound (j : ℕ) : fn (2*j+1) b ≤ fn (2*j+1) a := by
    have h : start (2*j+1)=1 := by simp [start]
    exact antitone _ (h ▸ ha) (h ▸ hb) hab
  unfold upper series
  apply add_le_add_right
  apply Summable.tsum_le_tsum bound
  · exact (abs_summable (m:=1) (by decide) (by simpa [start] using hb.out)).of_norm
  · exact (abs_summable (m:=1) (by decide) (by simpa [start] using ha.out)).of_norm

/-- Extend the layer sums to the two positive half-lines required in (8). -/
def ordinaryUpper (s : ℝ) := (max 1 s)*upper (max 1 s)/s
def ordinaryLower (s : ℝ) := lower (max 2 s)

theorem ordinaryUpper_eq {s : ℝ} (hs : 1≤s) : ordinaryUpper s = upper s := by
  rw [ordinaryUpper, max_eq_right hs]
  field_simp [show s≠0 by linarith]

theorem ordinaryLower_eq {s : ℝ} (hs : 2≤s) : ordinaryLower s = lower s := by
  simp [ordinaryLower, max_eq_right hs]

theorem ordinaryLower_cont : Continuous ordinaryLower :=
  lower_cont.comp_continuous (by fun_prop : Continuous (fun s : ℝ => max 2 s))
    (fun x => mem_Ici.mpr (le_max_left _ x))

theorem numerator_cont : Continuous (fun s : ℝ => max 1 s * upper (max 1 s)) :=
  (by fun_prop : Continuous (fun s : ℝ => max 1 s)).mul
    (upper_cont.comp_continuous (by fun_prop) (fun x => mem_Ici.mpr (le_max_left _ x)))

theorem ordinaryUpper_cont : ContinuousOn ordinaryUpper (Ioi 0) :=
  numerator_cont.continuousOn.div continuousOn_id (fun _ hx => ne_of_gt hx.out)

theorem ordinaryUpper_initial {s : ℝ} (_hs : 0<s) (h3 : s≤3) :
    ordinaryUpper s = initialMass/s := by
  unfold ordinaryUpper initialMass
  rw [upper_plateau (le_max_left _ _) (max_le (by norm_num) h3)]

theorem ordinaryLower_initial (h0 : lower 2=0) {s : ℝ} (hs : s≤2) : ordinaryLower s=0 := by
  simp [ordinaryLower, max_eq_left hs, h0]

theorem ordinaryLower_deriv {s : ℝ} (hs : 2<s) :
    HasDerivAt (fun x => x*ordinaryLower x) (ordinaryUpper (s-1)) s := by
  rw [ordinaryUpper_eq (by linarith)]
  apply (lower_deriv hs).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with x hx
  rw [ordinaryLower_eq hx.le]

private theorem ordinaryUpper_integral (h0 : lower 2=0) {s : ℝ} (hs : 2≤s) :
    s*ordinaryUpper s = initialMass + ∫ t in (2:ℝ)..s, ordinaryLower (t-1) := by
  have lc : Continuous (fun t : ℝ => ordinaryLower (t-1)) :=
    ordinaryLower_cont.comp (continuous_id.sub continuous_const)
  have z (a : ℝ) (ha : 2≤a) (ha3 : a≤3) : (∫ t in (2:ℝ)..a, ordinaryLower (t-1))=0 := by
    have agree : (∫ t in (2:ℝ)..a, ordinaryLower (t-1))=∫ _t in (2:ℝ)..a, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ha]
      intro x hx
      exact ordinaryLower_initial h0 (by linarith [hx.2])
    simpa using agree
  rw [ordinaryUpper_eq (by linarith)]
  by_cases h3 : s≤3
  · rw [z s hs h3, add_zero, upper_plateau (by linarith) h3, initialMass]
  · have hi : 3≤s := le_of_not_ge h3
    have ct : ContinuousOn (fun t => t*upper t) (Icc 3 s) :=
      continuousOn_id.mul (upper_cont.mono (fun _ h => mem_Ici.mpr (by linarith [h.1])))
    have v := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hi ct
      (f':=fun t : ℝ=>ordinaryLower (t-1)) (fun t ht => by
        rw [ordinaryLower_eq (by linarith [ht.1])]
        exact upper_deriv ht.1) (lc.intervalIntegrable 3 s)
    have j := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (lc.intervalIntegrable 2 3)
      (lc.intervalIntegrable 3 s)
    rw [z 3 (by norm_num) (by norm_num), zero_add] at j
    rw [←j,v,upper_plateau (by norm_num : (1:ℝ)≤3) (by norm_num),initialMass]
    ring

theorem ordinaryUpper_deriv (h0 : lower 2=0) {s : ℝ} (hs : 2<s) :
    HasDerivAt (fun x => x*ordinaryUpper x) (ordinaryLower (s-1)) s := by
  have lc : Continuous (fun t : ℝ => ordinaryLower (t-1)) :=
    ordinaryLower_cont.comp (continuous_id.sub continuous_const)
  have h := (intervalIntegral.integral_hasDerivAt_right (lc.intervalIntegrable 2 s)
    lc.stronglyMeasurable.stronglyMeasurableAtFilter lc.continuousAt).const_add initialMass
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with x hx using ordinaryUpper_integral h0 hx.le

/-- The sole boundary constant left to identify after proving the lower
endpoint equals zero is the value 2 exp(γ) of the initial upper mass. -/
theorem sieveFunctions_of_mass (h0 : lower 2=0) (hm : initialMass=c₀) :
    SieveFunctions ordinaryUpper ordinaryLower where
  upper_initial := fun _ hs h2 => (ordinaryUpper_initial hs (by linarith)).trans (by rw [hm])
  lower_initial := fun _ _ h2 => ordinaryLower_initial h0 h2
  upper_cont := continuousOn_id.mul ordinaryUpper_cont
  lower_cont := (continuous_id.mul ordinaryLower_cont).continuousOn
  upper_delay := fun _ hs => ordinaryUpper_deriv h0 hs
  lower_delay := fun _ hs => ordinaryLower_deriv hs
  upper_one := fun s hs => by rw [ordinaryUpper_eq hs]; exact upper_one s
  upper_antitone := fun _ ha _ hb hab => by
    rw [ordinaryUpper_eq ha.out,ordinaryUpper_eq hb.out]
    exact upper_antitone ha hb hab

theorem ordinaryLayerFunctions : LayerFunctions ordinaryUpper ordinaryLower fn where
  first := layerFunctions.first
  odd := fun s hs => by rw [ordinaryUpper_eq hs]; exact layerFunctions.odd s hs
  even := fun s hs => by rw [ordinaryLower_eq hs]; exact layerFunctions.even s hs
  nonnegative := layerFunctions.nonnegative

end
end LegendreP2.NestedLayers

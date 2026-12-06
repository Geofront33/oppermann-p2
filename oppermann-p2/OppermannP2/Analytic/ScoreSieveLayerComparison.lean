import OppermannP2.Analytic.ScoreSievePrefixIntegral
import LegendreP2.NestedLayers

/-! Comparison of the discrete Euler-score failure layers with BJS layers. -/

namespace OppermannP2.ScoreSieveLayerComparison

open EulerScoreLaw ScoreSieveAverage ScoreSieveFirstLayer
open Set MeasureTheory
open Volume (sieveVolume sieveVolume_pos)
open LegendreP2.NestedLayers (fn start A)

noncomputable section

private theorem coordinate_lower {z x : ℝ} {p cap k : ℕ} {ps : List ℕ}
    (positive : 0 < cap) (h : PrimeList x (p::ps)) (vol : sieveVolume z ≤ sieveVolume x)
    (domain : ¬Odd (k+2) → 2 ≤ scoreParam z cap) {u : ℝ}
    (hu : max (left p) (cut cap (decide (Odd (k+2)))) ≤ u) :
    start (k+1) ≤ budgetScale cap*u-1 := by
  have coord : scoreParam z cap ≤ budgetScale cap*u := by
    rw [scoreParam_eq]
    have vm : sieveVolume x ≤ max (left p) (cut cap (decide (Odd (k+2)))) := by
      rw [h.head_volume]
      exact le_max_left _ _
    exact mul_le_mul_of_nonneg_left (vol.trans (vm.trans hu))
      (budgetScale_pos positive).le
  by_cases odd : Odd (k+2)
  · have other : ¬Odd (k+1) := by
      rw [Nat.odd_iff] at odd ⊢
      omega
    rw [start,ite_eq_right other]
    have clip : cut cap true ≤ u := by simpa only [decide_eq_true odd] using (le_max_right _ _).trans hu
    have reached := mul_le_mul_of_nonneg_left clip (budgetScale_pos positive).le
    rw [scale_mul_cut positive] at reached
    linarith only [reached]
  · have other : Odd (k+1) := by
      rw [Nat.odd_iff] at odd ⊢
      omega
    rw [start,ite_eq_left other]
    linarith only [domain odd,coord]

/-- The scaled successor-layer bound also covers small positive scores at a tested stage. -/
theorem normalized_succ_scaled_le {k : ℕ} {z : ℝ} {ps : List ℕ} {cap : ℕ}
    (hz : 3 ≤ z) (h : PrimeList z ps) (positive : 0 < cap)
    (domain : ¬Odd (k+2) → 2 ≤ scoreParam z cap)
    (previous : ∀ {x : ℝ} {tail : List ℕ} {budget : ℕ}, 3 ≤ x → PrimeList x tail →
      0 < budget → start (k+1) ≤ scoreParam x budget →
      normalizedLayer budget (decide (Odd (k+1))) tail k ≤ fn (k+1) (scoreParam x budget)) :
    scoreParam z cap * normalizedLayer cap (decide (Odd (k+2))) ps (k+1) ≤
      ∫ t in Ioi (A (k+2) (scoreParam z cap)), fn (k+1) (t-1) := by
  let b := decide (Odd (k+2))
  let s := scoreParam z cap
  let f := fun t : ℝ => fn (k+1) (t-1)
  let g := fun u : ℝ => f (budgetScale cap*u)
  have fc : Continuous f := (LegendreP2.NestedLayers.continuous_fn (k+1)).comp
    (continuous_id.sub continuous_const)
  have gc : Continuous g := fc.comp (continuous_const.mul continuous_id)
  have compare : ∀ {x : ℝ} {p : ℕ} {tail : List ℕ} {u : ℝ},
      PrimeList x (p::tail) → sieveVolume z ≤ sieveVolume x → max (left p) (cut cap b) ≤ u → u ≤ right p →
      normalizedLayer ((cap:ℤ)-charge p) (!b) tail k ≤ g u := by
    intro x p tail u exactList vol hu below
    have lower := coordinate_lower (k:=k) positive exactList vol domain hu
    have one := (LegendreP2.NestedLayers.one_le_start (k+1)).trans lower
    have upos : 0 < u := (left_pos (by have := exactList.headSpec.2.1; omega)).trans_le
      ((le_max_left _ _).trans hu)
    obtain ⟨remaining,child⟩ := prefix_param exactList.headSpec.2.1 upos below (by linarith only [one])
    have parity : (!b) = decide (Odd (k+1)) := by
      dsimp [b]
      by_cases odd : Odd (k+2)
      · have notOdd : ¬Odd (k+1) := by rw [Nat.odd_iff] at odd ⊢; omega
        simp [odd,notOdd]
      · have yesOdd : Odd (k+1) := by rw [Nat.odd_iff] at odd ⊢; omega
        simp [odd,yesOdd]
    have cast := Int.toNat_of_nonneg remaining.le
    have childPos : 0 < ((cap:ℤ)-charge p).toNat := by omega
    have p3 : (3:ℝ)≤p := by exact_mod_cast exactList.headSpec.2.1
    rw [parity, ←cast]
    exact (previous p3 exactList.rest childPos (lower.trans child)).trans
      (LegendreP2.NestedLayers.antitone (k+1) lower (lower.trans child) child)
  have total := integrate_prefix hz h positive gc compare
  have alpha := budgetScale_pos positive
  have integralChange : (∫ u in max (sieveVolume z) (cut cap b)..max (sieveVolume 3) (cut cap b), g u) =
      (budgetScale cap)⁻¹ * ∫ t in A (k+2) s..budgetScale cap*max (sieveVolume 3) (cut cap b), f t := by
    have first : budgetScale cap*max (sieveVolume z) (cut cap b) = A (k+2) s := by
      rw [mul_max_of_nonneg _ _ alpha.le]
      rw [←scoreParam_eq]
      by_cases odd : Odd (k+2)
      · have bTrue : b=true := decide_eq_true odd
        rw [bTrue,scale_mul_cut positive,A,ite_eq_left odd,max_comm]
      · have bFalse : b=false := decide_eq_false odd
        rw [bFalse,A,ite_eq_right odd]
        simp only [cut,Bool.false_eq_true,ite_false,mul_zero]
        have scoreNonneg : 0 ≤ scoreParam z cap := by
          rw [scoreParam_eq]
          exact mul_nonneg alpha.le (sieveVolume_pos z).le
        exact max_eq_left scoreNonneg
    unfold g
    rw [intervalIntegral.integral_comp_mul_left f alpha.ne',first,smul_eq_mul]
  have finalIntegral := intervalIntegral.integral_interval_add_Ioi'
    (a:=A (k+2) s) (b:=budgetScale cap*max (sieveVolume 3) (cut cap b))
    (show IntervalIntegrable f volume (A (k+2) s) _ from fc.intervalIntegrable _ _)
    (LegendreP2.NestedLayers.shifted_integrable (k+1) _)
  have tailNonneg : 0 ≤ ∫ t in Ioi (budgetScale cap*max (sieveVolume 3) (cut cap b)), f t :=
    integral_nonneg (fun t => LegendreP2.NestedLayers.nonneg (k+1) (t-1))
  have reduceInt : (∫ t in A (k+2) s..budgetScale cap*max (sieveVolume 3) (cut cap b), f t) ≤
      ∫ t in Ioi (A (k+2) s), f t := by
    linarith only [finalIntegral,tailNonneg]
  rw [integralChange] at total
  have sharpened := total.trans (mul_le_mul_of_nonneg_left reduceInt (inv_nonneg.mpr alpha.le))
  have paid := mul_le_mul_of_nonneg_left sharpened alpha.le
  have cancel (v : ℝ) : budgetScale cap * ((budgetScale cap)⁻¹ * v) = v := by
    rw [←mul_assoc,mul_inv_cancel₀ alpha.ne',one_mul]
  rw [cancel] at paid
  change s*normalizedLayer cap b ps (k+1) ≤ ∫ t in Ioi (A (k+2) s), f t
  calc
    _ = budgetScale cap*((1/2:ℝ)*failureLayer law charge weight cap b ps (k+1)) := by
      rw [show s=budgetScale cap*sieveVolume z from scoreParam_eq z cap,
        ←density_eq_volume hz h,normalizedLayer]
      field_simp [(density_pos hz h).ne']
    _ ≤ _ := paid

theorem normalized_layer_le {k : ℕ} {z : ℝ} {ps : List ℕ} {cap : ℕ}
    (hz : 3 ≤ z) (h : PrimeList z ps) (positive : 0 < cap)
    (domain : start (k+1) ≤ scoreParam z cap) :
    normalizedLayer cap (decide (Odd (k+1))) ps k ≤ fn (k+1) (scoreParam z cap) := by
  induction k generalizing z ps cap with
  | zero =>
    have domainOne : 1 ≤ scoreParam z cap := by simpa [start] using domain
    rw [LegendreP2.NestedLayers.one_eq domainOne]
    have bound := normalized_first_layer hz h positive
    change normalizedLayer cap true ps 0 ≤ max 0 (3/scoreParam z cap-1) at bound
    have pos : 0 < scoreParam z cap := (by norm_num : (0:ℝ)<1).trans_le domainOne
    simp only [Nat.zero_add,show decide (Odd (1:ℕ))=true by decide]
    convert bound using 1
    rw [←max_div_div_right pos.le, zero_div, sub_div, div_self pos.ne']
  | succ k ih =>
    have d (even : ¬Odd (k+2)) : 2 ≤ scoreParam z cap := by
      simpa only [start,ite_eq_right even] using domain
    have bound := normalized_succ_scaled_le (k:=k) hz h positive d @ih
    have formula := LegendreP2.NestedLayers.step_shifted (n:=k+1) (by omega) domain
    rw [←formula] at bound
    apply le_of_mul_le_mul_left bound
    rw [scoreParam_eq]
    exact mul_pos (budgetScale_pos positive) (sieveVolume_pos z)

theorem normalized_second_layer {z : ℝ} {ps : List ℕ} {cap : ℕ}
    (hz : 3 ≤ z) (h : PrimeList z ps) (positive : 0 < cap) (hs : 2 ≤ scoreParam z cap) :
    normalizedLayer cap false ps 1 ≤ fn 2 (scoreParam z cap) := by
  have starts : start 2 = 2 := by norm_num [start, Nat.odd_iff]
  simpa only [show decide (Odd (2:ℕ))=false by decide] using
    normalized_layer_le (k:=1) hz h positive (starts.symm ▸ hs)

theorem normalized_first_layer_scaled {z : ℝ} {ps : List ℕ} {cap : ℕ}
    (hz : 3 ≤ z) (h : PrimeList z ps) (positive : 0 < cap) (hs : scoreParam z cap ≤ 1) :
    scoreParam z cap*normalizedLayer cap true ps 0 ≤ 3-scoreParam z cap := by
  let s := scoreParam z cap
  have sp : 0 < s := by
    change 0 < scoreParam z cap
    rw [scoreParam_eq]
    exact mul_pos (budgetScale_pos positive) (sieveVolume_pos z)
  have nonneg : 0 ≤ 3/s-1 := sub_nonneg.mpr ((le_div_iff₀ sp).mpr (by linarith only [hs]))
  have base := normalized_first_layer hz h positive
  change normalizedLayer cap true ps 0 ≤ max 0 (3/s-1) at base
  rw [max_eq_right nonneg] at base
  have scaled := mul_le_mul_of_nonneg_left base sp.le
  have cancel : s*(3/s-1)=3-s := by field_simp
  exact scaled.trans_eq cancel

/-- A tested successor layer has the same integrating region below score one. -/
theorem normalized_odd_succ_scaled_le_one {k : ℕ} {z : ℝ} {ps : List ℕ} {cap : ℕ}
    (hz : 3 ≤ z) (h : PrimeList z ps) (positive : 0 < cap) (odd : Odd (k+2))
    (hs : scoreParam z cap ≤ 1) :
    scoreParam z cap*normalizedLayer cap true ps (k+1) ≤ fn (k+2) 1 := by
  have bound := normalized_succ_scaled_le (k:=k) hz h positive
    (fun even => False.elim (even odd)) (@normalized_layer_le k)
  have cutoff : A (k+2) (scoreParam z cap) = 3 := by
    rw [A,ite_eq_left odd,max_eq_left (hs.trans (by norm_num))]
  rw [decide_eq_true odd,cutoff] at bound
  have formula := LegendreP2.NestedLayers.step_shifted (n:=k+1) (by omega) (s:=1)
    (by simp [start,odd])
  rw [A,ite_eq_left odd,max_eq_left (by norm_num : (1:ℝ)≤3),one_mul] at formula
  exact bound.trans_eq formula.symm

#print axioms normalized_layer_le
#print axioms normalized_second_layer
#print axioms normalized_odd_succ_scaled_le_one

end
end OppermannP2.ScoreSieveLayerComparison

import OppermannP2.Analytic.ScoreSieveFirstLayer

/-! Clipped integral transport for the discrete Euler-score failure layers. -/

namespace OppermannP2.ScoreSieveLayerComparison

open EulerScoreLaw ScoreSieveAverage ScoreSieveFirstLayer
open Set MeasureTheory
open Volume (sieveVolume sieveVolume_pos)

noncomputable section

def budgetScale (cap : ℕ) : ℝ := (cap:ℝ)*delta/constant

def cut (cap : ℕ) (tested : Bool) : ℝ := if tested then scale/(cap:ℝ) else 0

def normalizedLayer (budget : ℤ) (tested : Bool) (ps : List ℕ) (k : ℕ) : ℝ :=
  failureLayer law charge weight budget tested ps k / density weight ps

theorem budgetScale_pos {cap : ℕ} (positive : 0 < cap) : 0 < budgetScale cap := by
  unfold budgetScale
  exact div_pos (mul_pos (by exact_mod_cast positive) (by norm_num)) (by norm_num)

theorem scoreParam_eq (z : ℝ) (cap : ℕ) : scoreParam z cap = budgetScale cap * sieveVolume z := by
  unfold scoreParam budgetScale
  ring

theorem scale_mul_cut {cap : ℕ} (positive : 0 < cap) : budgetScale cap * cut cap true = 3 := by
  have capPos : (0:ℝ)<cap := by exact_mod_cast positive
  simp [budgetScale, cut]
  field_simp [capPos.ne']

/-- A physical prefix spends at most one unit after the Euler coordinate is scaled. -/
theorem prefix_param {p cap : ℕ} (hp : 3 ≤ p) {u : ℝ} (hu : 0 < u) (uRight : u ≤ right p)
    (inside : 1 < budgetScale cap*u) :
    0 < (cap:ℤ)-charge p ∧
    budgetScale cap*u-1 ≤ scoreParam (p:ℝ) (((cap:ℤ)-charge p).toNat) := by
  let q := delta/constant
  have qPos : 0 < q := by norm_num [q]
  have quPos : 0 < q*u := mul_pos qPos hu
  have score := charge_le_euler_point hp hu uRight
  have cost : (charge p:ℝ)*(q*u) ≤ 1 := by
    have paid := mul_le_mul_of_nonneg_right score quPos.le
    have eq : constant/delta/u*(q*u)=1 := by dsimp [q]; field_simp
    exact paid.trans_eq eq
  have domain : 1 < (cap:ℝ)*(q*u) := by
    convert inside using 1
    unfold q budgetScale
    ring
  have realPos : 0 < (cap:ℝ)-(charge p:ℝ) := by
    apply pos_of_mul_pos_left ?_ quPos.le
    rw [sub_mul]
    linarith only [cost,domain]
  have integerPos : 0 < (cap:ℤ)-charge p := by exact_mod_cast realPos
  have cast : ((((cap:ℤ)-charge p).toNat:ℕ):ℝ) = (cap:ℝ)-(charge p:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg integerPos.le
  refine ⟨integerPos,?_⟩
  calc
    _ ≤ ((cap:ℝ)-(charge p:ℝ))*(q*u) := by
      unfold budgetScale q at *
      rw [sub_mul]
      ring_nf at cost ⊢
      linarith only [cost]
    _ ≤ ((cap:ℝ)-(charge p:ℝ))*(q*right p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left uRight qPos.le) realPos.le
    _ = _ := by rw [scoreParam,cast]; unfold q right; ring

theorem selected_length {p cap : ℕ} (hp : 1 < p) (positive : 0 < cap) (tested : Bool) :
    (right p-left p)*passProbability law cap tested p =
      max (right p) (cut cap tested)-max (left p) (cut cap tested) := by
  cases tested
  · rw [pass_unchecked hp, mul_one]
    simp [cut,max_eq_left (right_pos p).le,max_eq_left (left_pos hp).le]
  · rw [pass_measure_eq_clipped_compl hp positive]
    simp only [cut, ite_true]
    have reorg (a c : ℝ) : a-min a c = max a c-c := by
      rcases le_total a c with before | beyond
      · simp [min_eq_left before,max_eq_right before]
      · simp [min_eq_right beyond,max_eq_left beyond]
    rw [reorg,reorg]
    ring

theorem density_pos {z : ℝ} {ps : List ℕ} (hz : 3 ≤ z) (h : PrimeList z ps) :
    0 < density weight ps := by
  have d := density_eq_volume hz h
  have v := sieveVolume_pos z
  linarith only [d,v]

private theorem weighted_child {ps : List ℕ} {p : ℕ} (hp : 3 ≤ p) (h : PrimeList p ps)
    (cap : ℕ) (tested : Bool) (k : ℕ) :
    (1/2:ℝ) * (weight p*passProbability law cap tested p *
      failureLayer law charge weight ((cap:ℤ)-charge p) (!tested) ps k) =
    ((right p-left p)*passProbability law cap tested p)*
      normalizedLayer ((cap:ℤ)-charge p) (!tested) ps k := by
  have hpReal : (3:ℝ)≤p := by exact_mod_cast hp
  have d := density_eq_volume hpReal h
  have den := density_pos hpReal h
  rw [interval_length,normalizedLayer,show right p = (1/2:ℝ)*density weight ps from d.symm]
  rw [show weight p = (p:ℝ)⁻¹ from rfl]
  have pp : (p:ℝ) ≠ 0 := by exact_mod_cast (by omega : p≠0)
  field_simp [den.ne',pp]

/-- Sum prefix contributions by adjoining their clipped Euler-product intervals. -/
theorem integrate_prefix {z : ℝ} {ps : List ℕ} {cap k : ℕ} {tested : Bool}
    (hz : 3 ≤ z) (h : PrimeList z ps) (positive : 0 < cap)
    {g : ℝ → ℝ} (cont : Continuous g)
    (localBound : ∀ {x : ℝ} {p : ℕ} {tail : List ℕ} {u : ℝ},
      PrimeList x (p::tail) → sieveVolume z ≤ sieveVolume x →
      max (left p) (cut cap tested) ≤ u → u ≤ right p →
      normalizedLayer ((cap:ℤ)-charge p) (!tested) tail k ≤ g u) :
    (1/2:ℝ)*failureLayer law charge weight cap tested ps (k+1) ≤
      ∫ u in max (sieveVolume z) (cut cap tested)..max (sieveVolume 3) (cut cap tested), g u := by
  induction ps generalizing z with
  | nil => rw [h.nil_volume hz]; simp [failureLayer]
  | cons p ps ih =>
    have hp : (3:ℝ)≤p := by exact_mod_cast h.headSpec.2.1
    have vOrder : sieveVolume z ≤ sieveVolume p := EulerVolumeUpper.volume_antitone h.headSpec.2.2.le
    have tail := ih hp h.rest (fun hx ho low high => localBound hx (vOrder.trans ho) low high)
    rw [h.head_volume]
    simp only [failureLayer, mul_add]
    rw [weighted_child h.headSpec.2.1 h.rest,selected_length (by have := h.headSpec.2.1; omega) positive]
    change _ ≤ ∫ u in max (left p) (cut cap tested)..max (sieveVolume 3) (cut cap tested), g u
    have term : (max (right p) (cut cap tested)-max (left p) (cut cap tested))*
        normalizedLayer ((cap:ℤ)-charge p) (!tested) ps k ≤
        ∫ u in max (left p) (cut cap tested)..max (right p) (cut cap tested), g u := by
      rcases le_total (cut cap tested) (right p) with active | inactive
      · rw [max_eq_left active]
        have order := max_le (left_lt_right (by have := h.headSpec.2.1; omega)).le active
        have mono := intervalIntegral.integral_mono_on (μ:=volume) order
          (continuous_const.intervalIntegrable _ _) (cont.intervalIntegrable _ _)
          (fun u hu => localBound h le_rfl hu.1 hu.2)
        simpa only [intervalIntegral.integral_const,smul_eq_mul] using mono
      · have smaller := (left_lt_right (by have := h.headSpec.2.1; omega)).le.trans inactive
        simp only [max_eq_right inactive,max_eq_right smaller,sub_self,zero_mul,intervalIntegral.integral_same,le_refl]
    have total := add_le_add tail term
    refine total.trans_eq ?_
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _)

#print axioms prefix_param
#print axioms integrate_prefix

end
end OppermannP2.ScoreSieveLayerComparison

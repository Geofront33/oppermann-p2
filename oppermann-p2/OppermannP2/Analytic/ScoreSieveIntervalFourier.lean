import LegendreP2.ComparisonHalfInversion
import OppermannP2.Analytic.ScoreSieveLevelAverage
import Mathlib.Data.ZMod.ValMinAbs

/-! When two bounds compare the same shifted row score to a column,
expand their interval with one frequency. The column carries the
difference of its two endpoint phases. -/

namespace OppermannP2.ScoreSieveIntervalFourier

open Finset Complex LegendreP2.Comparison.Half
open LegendreP2.Comparison ScoreSieveLevelAverage
open private bounded_ext from OppermannP2.Analytic.ScoreSieveWordMasksTransport

noncomputable section

variable {D : ℕ} [NeZero D]

theorem step_inversion {a b : ℕ} (ha : a < D) (hb : b < D) :
    (∑ t : ZMod (2*D), coeff D t *
      ZMod.stdAddChar (t*((a:ZMod (2*D))+1-(b:ZMod (2*D))))) =
      if a < b then 1 else 0 := by
  let e : Fin (2*D) ≃ ZMod (2*D) :=
    ⟨fun i => (i.val : ZMod (2*D)), fun k => ⟨k.val, k.val_lt⟩,
      fun i => Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]),
      ZMod.natCast_zmod_val⟩
  rw [← e.sum_comp]
  change (∑ i : Fin (2*D), coeff D (i.val:ZMod (2*D)) *
    ZMod.stdAddChar ((i.val:ZMod (2*D))*((a:ZMod (2*D))+1-(b:ZMod (2*D))))) = _
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => coeff D (k:ZMod (2*D)) *
    ZMod.stdAddChar ((k:ZMod (2*D))*((a:ZMod (2*D))+1-(b:ZMod (2*D)))))]
  convert inversion ha hb using 1
  apply sum_congr rfl
  intro k _
  rw [mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  push_cast
  ring

/-- The two endpoint phases depend on the column alone. Their difference
vanishes at frequency zero. -/
def endpointDifference (D lower upper : ℕ) [NeZero D] (t : ZMod (2*D)) : ℂ :=
  ZMod.stdAddChar (-(upper : ZMod (2*D))*t) -
    ZMod.stdAddChar (-(lower : ZMod (2*D))*t)

@[simp] theorem endpointDifference_zero (lower upper : ℕ) :
    endpointDifference D lower upper 0 = 0 := by
  simp [endpointDifference, AddChar.map_zero_eq_one]

/-- The endpoint difference has a width-dependent bound at each
centered frequency, including the exact cancellation at zero. -/
theorem endpointDifference_norm (lower upper : ℕ) (order : lower ≤ upper) (k : ℤ) :
    ‖endpointDifference D lower upper (k:ZMod (2*D))‖ ≤
      min 2 (Real.pi * (upper-lower:ℕ) * |(k:ℝ)| / D) := by
  have unit (z : ZMod (2*D)) : ‖(ZMod.stdAddChar z : ℂ)‖ = 1 := Circle.norm_coe _
  apply le_min
  · unfold endpointDifference
    exact (norm_sub_le _ _).trans_eq (by rw [unit, unit]; norm_num)
  have phase : endpointDifference D lower upper (k:ZMod (2*D)) =
      ZMod.stdAddChar (-(lower : ZMod (2*D))*(k:ZMod (2*D))) *
      (ZMod.stdAddChar ((((lower:ℤ)-(upper:ℤ))*k : ℤ) : ZMod (2*D)) - 1) := by
    rw [endpointDifference, mul_sub, mul_one, ← AddChar.map_add_eq_mul]
    push_cast
    congr 2
    ring
  rw [phase, norm_mul, unit, one_mul, ZMod.stdAddChar_coe]
  let x : ℝ := Real.pi * ((lower:ℝ)-(upper:ℝ)) * (k:ℝ) / D
  have e : (2:ℂ)*↑Real.pi*I*↑(((lower:ℤ)-(upper:ℤ))*k) / ↑(2*D) = I * (x:ℂ) := by
    dsimp [x]
    push_cast
    ring
  rw [e]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  have leReal : (lower:ℝ) ≤ upper := by exact_mod_cast order
  have absD : |(D:ℝ)| = (D:ℝ) := abs_of_nonneg (Nat.cast_nonneg D)
  rw [Real.norm_eq_abs]
  dsimp [x]
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg Real.pi_pos.le, abs_sub_comm (lower:ℝ),
    abs_of_nonneg (sub_nonneg.mpr leReal), absD, Nat.cast_sub order]

theorem interval_inversion {a lower upper : ℕ} (ha : a < D) (hlo : lower ≤ upper)
    (hhi : upper < D) :
    (∑ t : ZMod (2*D), coeff D t * ZMod.stdAddChar (t*((a:ZMod (2*D))+1)) *
      endpointDifference D lower upper t) = if lower ≤ a ∧ a < upper then 1 else 0 := by
  have step (b : ℕ) :
      (∑ t : ZMod (2*D), coeff D t * ZMod.stdAddChar (t*((a:ZMod (2*D))+1)) *
        ZMod.stdAddChar (-(b:ZMod (2*D))*t)) =
      ∑ t : ZMod (2*D), coeff D t *
        ZMod.stdAddChar (t*((a:ZMod (2*D))+1-(b:ZMod (2*D)))) := by
    apply sum_congr rfl
    intro t _
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [endpointDifference, mul_sub]
  rw [sum_sub_distrib, step, step, step_inversion ha hhi, step_inversion ha (hlo.trans_lt hhi)]
  by_cases h : a < lower
  · simp [h, h.trans_le hlo, not_le_of_gt h]
  · simp [h, le_of_not_gt h]

/-- Width of a column interval controls its contribution to the joint
shift cost, uniformly over all the columns in a physical rectangle. -/
def widthFactor (D maxWidth : ℕ) (t : ZMod (2*D)) : ℝ :=
  min 2 (Real.pi * maxWidth * |(t.valMinAbs:ℝ)| / D)

open scoped Classical in
theorem transport_shifted_interval {α β : Type*} (W maxWidth : ℕ)
    (rowScore pivotScore : α → ℕ) (lowerEnd upperEnd cutoffScore : β → ℕ)
    (hrow : ∀ i, rowScore i + 2*(W-1) < D) (hpivot : ∀ i, pivotScore i + 2*(W-1) < D)
    (hlast : ∀ j, upperEnd j < D) (hcutoff : ∀ j, cutoffScore j < D)
    (hwidth : ∀ j, upperEnd j - lowerEnd j ≤ maxWidth)
    (weight : α → ℕ → ℂ) (envelope : ZMod (2*D) → ℝ)
    (hn : ∀ t, 0 ≤ envelope t) (hphase : ∀ i t, ‖rowPhase W (weight i) t‖ ≤ envelope t)
    {A : Finset α} {B : Finset β} {K : α → β → ℂ} {S : ℝ} (hK : Bounded A B K S) :
    Bounded A B (fun i j =>
      ((W:ℂ)⁻¹^2 * ∑ u ∈ range W, ∑ v ∈ range W, weight i (u+v) *
        (if pivotScore i+u+v < cutoffScore j ∧ lowerEnd j ≤ rowScore i+u+v ∧ rowScore i+u+v < upperEnd j then 1 else 0)) *
        K i j)
      ((letI : DecidableEq Bool := Classical.decEq Bool
        ∑ f : Bool → ZMod (2*D), (‖coeff D (f true)‖ * widthFactor D maxWidth (f true)) *
          ‖coeff D (f false)‖ * envelope (∑ l, f l)) * S) := by
  let left (b : Bool) (i : α) : ZMod (2*D) := if b then (rowScore i:ZMod (2*D))+1 else (pivotScore i:ZMod (2*D))+1
  let right (b : Bool) (j : β) : ZMod (2*D) := if b then 0 else -(cutoffScore j:ZMod (2*D))
  let column (b : Bool) (j : β) (t : ZMod (2*D)) :=
    if b then (if lowerEnd j ≤ upperEnd j then endpointDifference D (lowerEnd j) (upperEnd j) t else 0) else 1
  let cap (b : Bool) (t : ZMod (2*D)) := if b then widthFactor D maxWidth t else 1
  have cap_nonneg (b : Bool) (t : ZMod (2*D)) : 0 ≤ cap b t := by
    cases b
    · simp [cap]
    · simp [cap, widthFactor]
      positivity
  have col_bound (b : Bool) (j : β) (t : ZMod (2*D)) : ‖column b j t‖ ≤ cap b t := by
    cases b
    · simp [column, cap]
    · by_cases order : lowerEnd j ≤ upperEnd j
      · simp only [column, cap, ite_true, ite_eq_left order, widthFactor]
        have h := endpointDifference_norm (D := D) (lowerEnd j) (upperEnd j) order t.valMinAbs
        rw [ZMod.coe_valMinAbs] at h
        exact h.trans (min_le_min le_rfl (by gcongr; exact_mod_cast hwidth j))
      · simpa [column, order] using cap_nonneg true t
  have trans := transport_weighted_joint_shift_columns W (fun _ => coeff D) left right
    column cap cap_nonneg col_bound weight envelope hn hphase hK
  simp only [Fintype.prod_bool, cap, Bool.false_eq_true, ite_true, ite_false, mul_one]
    at trans
  apply bounded_ext trans
  intro i j
  congr 2
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  have bound : u+v ≤ 2*(W-1) := by
    have hu' := mem_range.mp hu
    have hv' := mem_range.mp hv
    omega
  have hr : rowScore i+u+v < D := by have := hrow i; omega
  have hp : pivotScore i+u+v < D := by have := hpivot i; omega
  simp only [left, right, column, Bool.false_eq_true, ite_true, ite_false, mul_one, add_zero]
  have pivot_eq : (∑ t : ZMod (2*D), coeff D t * ZMod.stdAddChar
      (t * ((pivotScore i:ZMod (2*D))+1+ -(cutoffScore j:ZMod (2*D))+
        (u:ZMod (2*D))+(v:ZMod (2*D))))) =
      if pivotScore i+u+v < cutoffScore j then 1 else 0 := by
    convert step_inversion hp (hcutoff j) using 1
    apply sum_congr rfl
    intro t _
    congr 2
    push_cast
    ring
  rw [pivot_eq]
  by_cases order : lowerEnd j ≤ upperEnd j
  · simp only [ite_eq_left order]
    have row_eq : (∑ t : ZMod (2*D), (coeff D t * endpointDifference D (lowerEnd j) (upperEnd j) t) *
        ZMod.stdAddChar (t * ((rowScore i:ZMod (2*D))+1+(u:ZMod (2*D))+(v:ZMod (2*D))))) =
        if lowerEnd j ≤ rowScore i+u+v ∧ rowScore i+u+v < upperEnd j then 1 else 0 := by
      convert interval_inversion hr order (hlast j) using 1
      apply sum_congr rfl
      intro t _
      push_cast
      rw [show (rowScore i:ZMod (2*D))+1+u+v = (rowScore i:ZMod (2*D))+u+v+1 by ring]
      ring
    rw [row_eq]
    split_ifs <;> simp_all
  · have impossible : ¬(lowerEnd j ≤ rowScore i+u+v ∧ rowScore i+u+v < upperEnd j) := by omega
    simp [order, impossible]

open scoped Classical in
/-- A narrow interval and any finite family of strict comparisons share
one shift average. Prefix clipping can depend on the same column as the
interval endpoints. A comparison of prime keys uses shift rate zero. -/
theorem transport_column_clipped_strip {ι α β : Type*} [Fintype ι] (W maxWidth : ℕ)
    (rate : ι → ℕ) (rowScore : α → ℕ) (lowerEnd upperEnd : β → ℕ)
    (lhs : ι → α → ℕ) (rhs : ι → β → ℕ)
    (hrow : ∀ i, rowScore i + 2*(W-1) < D) (hupper : ∀ j, upperEnd j < D)
    (hlhs : ∀ k i, lhs k i + rate k*(2*(W-1)) < D) (hrhs : ∀ k j, rhs k j < D)
    (hwidth : ∀ j, upperEnd j - lowerEnd j ≤ maxWidth)
    (weight : β → ℕ → ℂ) (envelope : ZMod (2*D) → ℝ)
    (hn : ∀ t, 0 ≤ envelope t) (hphase : ∀ j t, ‖rowPhase W (weight j) t‖ ≤ envelope t)
    {A : Finset α} {B : Finset β} {K : α → β → ℂ} {S : ℝ} (hK : Bounded A B K S) :
    Bounded A B (fun i j => ((W:ℂ)⁻¹^2 * ∑ u ∈ range W, ∑ v ∈ range W, weight j (u+v) *
      (if (lowerEnd j ≤ rowScore i+(u+v) ∧ rowScore i+(u+v) < upperEnd j) ∧
        (∀ k, lhs k i + rate k*(u+v) < rhs k j) then 1 else 0)) * K i j)
      ((letI : DecidableEq (Option ι) := Classical.decEq _
        ∑ f : Option ι → ZMod (2*D), (∏ l, ‖coeff D (f l)‖) * widthFactor D maxWidth (f none) *
          envelope (f none + ∑ k, f (some k) * rate k)) * S) := by
  let speed : Option ι → ZMod (2*D) := fun k => k.elim 1 (fun l => rate l)
  let left (k : Option ι) (i : α) : ZMod (2*D) :=
    k.elim ((rowScore i:ZMod (2*D))+1) (fun l => (lhs l i:ZMod (2*D))+1)
  let right (k : Option ι) (j : β) : ZMod (2*D) := k.elim 0 (fun l => -(rhs l j:ZMod (2*D)))
  let column (k : Option ι) (j : β) (t : ZMod (2*D)) := k.elim
    (if lowerEnd j ≤ upperEnd j then endpointDifference D (lowerEnd j) (upperEnd j) t else 0) (fun _ => 1)
  let cap (k : Option ι) (t : ZMod (2*D)) := k.elim (widthFactor D maxWidth t) (fun _ => 1)
  have cap_nonneg (k : Option ι) (t : ZMod (2*D)) : 0 ≤ cap k t := by
    cases k with
    | none => simp [cap, widthFactor]; positivity
    | some k => simp [cap]
  have col_bound (k : Option ι) (j : β) (t : ZMod (2*D)) : ‖column k j t‖ ≤ cap k t := by
    cases k with
    | some k => simp [column, cap]
    | none =>
      by_cases order : lowerEnd j ≤ upperEnd j
      · simp only [column, cap, Option.elim_none, ite_eq_left order, widthFactor]
        have h := endpointDifference_norm (D := D) (lowerEnd j) (upperEnd j) order t.valMinAbs
        rw [ZMod.coe_valMinAbs] at h
        exact h.trans (min_le_min le_rfl (by gcongr; exact_mod_cast hwidth j))
      · simpa [column, order] using cap_nonneg none t
  have transport := transport_column_clipped_factors W speed (fun _ => coeff D) left right
    column cap cap_nonneg col_bound weight envelope hn hphase hK
  have product_cap (f : Option ι → ZMod (2*D)) :
      (∏ l, ‖coeff D (f l)‖ * cap l (f l)) = (∏ l, ‖coeff D (f l)‖) * widthFactor D maxWidth (f none) := by
    simp only [Fintype.prod_option, cap, Option.elim_none, Option.elim_some, mul_one]
    ring
  simp only [product_cap, Fintype.sum_option, speed, Option.elim_none, Option.elim_some, mul_one] at transport
  apply bounded_ext transport
  intro i j
  congr 2
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  have bound : u+v ≤ 2*(W-1) := by
    have hu' := mem_range.mp hu
    have hv' := mem_range.mp hv
    omega
  have hr : rowScore i+(u+v) < D := (Nat.add_le_add_left bound _).trans_lt (hrow i)
  have gate (k : ι) : (∑ t : ZMod (2*D), coeff D t * ZMod.stdAddChar (t *
      ((lhs k i:ZMod (2*D))+1 + -(rhs k j:ZMod (2*D)) +
        (rate k:ZMod (2*D))*((u:ZMod (2*D))+(v:ZMod (2*D)))))) =
      if lhs k i + rate k*(u+v) < rhs k j then 1 else 0 := by
    have hk : lhs k i + rate k*(u+v) < D :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _).trans_lt (hlhs k i)
    have address : (lhs k i:ZMod (2*D))+1 + -(rhs k j:ZMod (2*D)) +
        (rate k:ZMod (2*D))*((u:ZMod (2*D))+(v:ZMod (2*D))) =
        ((lhs k i + rate k*(u+v):ℕ):ZMod (2*D))+1-(rhs k j:ZMod (2*D)) := by
      push_cast
      ring
    simp_rw [address]
    exact step_inversion hk (hrhs k j)
  simp only [Fintype.prod_option, left, right, column, Option.elim_none, Option.elim_some,
    mul_one, one_mul, add_zero, gate, Finset.prod_boole]
  by_cases order : lowerEnd j ≤ upperEnd j
  · simp only [ite_eq_left order]
    have band : (∑ t : ZMod (2*D), (coeff D t * endpointDifference D (lowerEnd j) (upperEnd j) t) *
      ZMod.stdAddChar (t * ((rowScore i:ZMod (2*D))+1+((u:ZMod (2*D))+(v:ZMod (2*D)))))) =
      if lowerEnd j ≤ rowScore i+(u+v) ∧ rowScore i+(u+v) < upperEnd j then 1 else 0 := by
      have address : (rowScore i:ZMod (2*D))+1+((u:ZMod (2*D))+(v:ZMod (2*D))) =
          ((rowScore i+(u+v):ℕ):ZMod (2*D))+1 := by
        push_cast
        ring
      simp_rw [address]
      convert interval_inversion hr order (hupper j) using 1
      apply sum_congr rfl
      intro t _
      ac_rfl
    rw [band]
    split_ifs <;> simp_all
  · have emptyBand : ¬(lowerEnd j ≤ rowScore i+(u+v) ∧ rowScore i+(u+v) < upperEnd j) := by omega
    simp [order, emptyBand]

#print axioms interval_inversion
#print axioms endpointDifference_norm
#print axioms transport_shifted_interval
#print axioms transport_column_clipped_strip

end
end OppermannP2.ScoreSieveIntervalFourier

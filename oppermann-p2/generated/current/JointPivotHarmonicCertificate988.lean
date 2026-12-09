import JointPivotHarmonicNumeric988
import JointPivotLossMoment1077

open OppermannP2.JointPivotNumeric1000 (rounded_nonneg)

/-! Check the reusable shape quotes once, before applying the fixed loss moment. -/
namespace OppermannP2.JointPivotHarmonicNumeric988

open Finset Real
open PrefixCrossedMomentsAudit (dyad)
open JointPivotLossMoment1077 (crossedMoment areaMoment lossWeight)
open scoped Classical

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem unchecked_shapes : (List.range (shapeCount false)).all (shapeOK false) = true :=
  by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked_shapes : (List.range (shapeCount true)).all (shapeOK true) = true :=
  by decide +kernel

theorem verified_shape (mode : Bool) (code : ℕ) (inside : code < shapeCount mode) :
    let (k,l) := shapePosition mode code
    let w := widthQ k l
    pair mode w ≤ pairWord mode code ∧
      norm mode (mass mode w) (bottom mode w) (top mode w) (longStart mode k l) ≤ normWord mode code := by
  have all : (List.range (shapeCount mode)).all (shapeOK mode) = true := by
    cases mode
    · exact unchecked_shapes
    · exact checked_shapes
  have output := List.all_eq_true.mp all code (List.mem_range.mpr inside)
  exact of_decide_eq_true output

section FiniteAudit

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private theorem unchecked0 : blockWeight false 0 ≤ blockCap false 0 := by decide +kernel
private theorem unchecked1 : blockWeight false 1 ≤ blockCap false 1 := by decide +kernel
private theorem unchecked2 : blockWeight false 2 ≤ blockCap false 2 := by decide +kernel
private theorem unchecked3 : blockWeight false 3 ≤ blockCap false 3 := by decide +kernel
private theorem unchecked4 : blockWeight false 4 ≤ blockCap false 4 := by decide +kernel
private theorem unchecked5 : blockWeight false 5 ≤ blockCap false 5 := by decide +kernel
private theorem unchecked6 : blockWeight false 6 ≤ blockCap false 6 := by decide +kernel
private theorem unchecked7 : blockWeight false 7 ≤ blockCap false 7 := by decide +kernel
private theorem unchecked8 : blockWeight false 8 ≤ blockCap false 8 := by decide +kernel
private theorem unchecked9 : blockWeight false 9 ≤ blockCap false 9 := by decide +kernel
private theorem unchecked10 : blockWeight false 10 ≤ blockCap false 10 := by decide +kernel
private theorem unchecked11 : blockWeight false 11 ≤ blockCap false 11 := by decide +kernel
private theorem checked0 : blockWeight true 0 ≤ blockCap true 0 := by decide +kernel
private theorem checked1 : blockWeight true 1 ≤ blockCap true 1 := by decide +kernel
private theorem checked2 : blockWeight true 2 ≤ blockCap true 2 := by decide +kernel
private theorem checked3 : blockWeight true 3 ≤ blockCap true 3 := by decide +kernel
private theorem checked4 : blockWeight true 4 ≤ blockCap true 4 := by decide +kernel
private theorem checked5 : blockWeight true 5 ≤ blockCap true 5 := by decide +kernel

private theorem checked6 : blockWeight true 6 ≤ blockCap true 6 := by decide +kernel

private theorem verified_block (mode : Bool) (b : ℕ) (hb : b < blockCount mode) :
    blockWeight mode b ≤ blockCap mode b := by
  cases mode
  · have small : b < 12 := hb
    interval_cases b <;> first | exact unchecked0 | exact unchecked1 | exact unchecked2 | exact unchecked3 | exact unchecked4 | exact unchecked5 | exact unchecked6 | exact unchecked7 | exact unchecked8 | exact unchecked9 | exact unchecked10 | exact unchecked11
  · have small : b < 7 := hb
    interval_cases b <;> first | exact checked0 | exact checked1 | exact checked2 | exact checked3 | exact checked4 | exact checked5 | exact checked6

private theorem blocks_eq (mode : Bool) (n : ℕ) :
    (∑ k∈range (4*n),rowWeight mode k) = ∑ b∈range n,blockWeight mode b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    conv_rhs => rw [sum_range_succ]
    rfl

private theorem rows_eq_blocks (mode : Bool) :
    (∑ k∈range (shortCells mode),rowWeight mode k) =
      ∑ b∈range (blockCount mode),blockWeight mode b := by
  rw [←blocks_eq]
  have fit : shortCells mode ≤ 4*blockCount mode := by cases mode <;> decide
  apply sum_subset (range_mono fit)
  intro k _ outside
  exact ite_eq_right (fun h => outside (mem_range.mpr h))

theorem rational_moment_le (mode : Bool) : rationalMoment mode ≤ momentCap mode := by
  unfold rationalMoment
  rw [rows_eq_blocks]
  refine (add_le_add (sum_le_sum (fun b hb => verified_block mode b (mem_range.mp hb))) le_rfl).trans ?_
  cases mode <;> decide +kernel

end FiniteAudit

private theorem q_weight (k : ℕ) : lossWeight k ≤ (dyadicStep:ℝ)^k := by
  have one : dyad (-(1/2:ℝ)) ≤ (dyadicStep:ℝ) := by
    have := PrefixCrossedConstantsAudit.dyadic_negative_cap (-1/2) 0.7071069
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simpa only [dyadicStep,dyad,Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,neg_div] using this
  have eq : lossWeight k = (dyad (-(1/2:ℝ)))^k := by
    unfold lossWeight dyad
    rw [rpow_mul (by norm_num : (0:ℝ)≤2),rpow_natCast]
  rw [eq]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) one k

local notation "Geo" => PrefixCrossedMomentsAudit.G

private theorem q_geom : Geo (1/2) ≤ (geometric:ℝ) := by
  simpa only [geometric,PrefixCrossedMomentsAudit.G,dyad,neg_div,show ((3.41422:ℚ):ℝ)=3.41422 by norm_num] using
    PrefixCrossedConstantsAudit.geometric_half

private theorem q_geom0 : 0 ≤ Geo (1/2) := by
  have q : dyad (-(1/2:ℝ)) < 1 :=
    (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (by norm_num : (-(1/2:ℝ))<0)).trans_eq (rpow_zero _)
  exact inv_nonneg.mpr (sub_nonneg.mpr q.le)

theorem crossed_moment_le (mode : Bool) :
    crossedMoment nearCells (shortCells mode) (fun k l => (nearCost mode k l:ℝ))
      (fun k => (areaCost mode k:ℝ)) (1/2) ≤ (momentCap mode:ℝ) := by
  have n0 (k l : ℕ) : 0 ≤ (nearCost mode k l:ℝ) := Rat.cast_nonneg.mpr (rounded_nonneg _)
  have a0 (k : ℕ) : 0 ≤ (areaCost mode k:ℝ) := Rat.cast_nonneg.mpr (rounded_nonneg _)
  have w0 (k : ℕ) : 0 ≤ lossWeight k := Real.rpow_nonneg (by norm_num) _
  have area0 (k : ℕ) : 0 ≤ areaMoment nearCells (fun k l => (nearCost mode k l:ℝ))
      (fun k => (areaCost mode k:ℝ)) k := by
    unfold areaMoment
    exact add_nonneg (sum_nonneg (fun l _ => mul_nonneg (n0 k l) (w0 l)))
      (mul_nonneg (mul_nonneg (a0 k) (w0 nearCells)) q_geom0)
  have rowCap (k : ℕ) (hk : k∈range (shortCells mode)) :
      areaMoment nearCells (fun k l => (nearCost mode k l:ℝ)) (fun k => (areaCost mode k:ℝ)) k*
        lossWeight k ≤ (rowWeight mode k:ℝ) := by
    unfold rowWeight areaMoment
    rw [ite_eq_left (mem_range.mp hk)]
    push_cast
    have main (l : ℕ) : (nearCost mode k l:ℝ)*lossWeight l ≤
        (nearCost mode k l:ℝ)*(dyadicStep:ℝ)^l :=
      mul_le_mul_of_nonneg_left (q_weight l) (n0 k l)
    have area : (areaCost mode k:ℝ)*lossWeight nearCells*Geo (1/2) ≤
        (areaCost mode k:ℝ)*(dyadicStep:ℝ)^nearCells*(geometric:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (q_weight nearCells) (a0 k)) q_geom q_geom0
        (mul_nonneg (a0 k) (by unfold dyadicStep; positivity))
    have bound := add_le_add (sum_le_sum (fun l (_ : l∈range nearCells) => main l)) area
    exact mul_le_mul bound (q_weight k) (w0 k) ((area0 k).trans bound)
  have tail : ((1/2:ℝ)*Geo (1/2))*lossWeight (shortCells mode)*Geo (1/2) ≤ (shortTail mode:ℝ) := by
    unfold shortTail
    push_cast
    have q : Geo (1/2)*Geo (1/2) ≤ (geometric:ℝ)^2 := by
      rw [←pow_two]
      exact pow_le_pow_left₀ q_geom0 q_geom _
    calc
      _ = (Geo (1/2)*Geo (1/2))*lossWeight (shortCells mode)/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul q (q_weight _) (w0 _) (sq_nonneg _)) (by norm_num)
  have output : (rationalMoment mode:ℝ) ≤ (momentCap mode:ℝ) := Rat.cast_le.mpr (rational_moment_le mode)
  unfold crossedMoment
  calc
    _ ≤ (∑ k∈range (shortCells mode),(rowWeight mode k:ℝ))+(shortTail mode:ℝ) :=
      add_le_add (sum_le_sum rowCap) tail
    _ = (rationalMoment mode:ℝ) := by unfold rationalMoment; push_cast; rfl
    _ ≤ _ := output

theorem paid_cap : (22.807:ℚ)*momentCap false+0.046015*momentCap true ≤ 0.00312 := by
  norm_num [momentCap]

#print axioms rational_moment_le
#print axioms crossed_moment_le
end OppermannP2.JointPivotHarmonicNumeric988

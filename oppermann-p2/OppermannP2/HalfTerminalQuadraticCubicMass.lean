import OppermannP2.HalfTerminalQuadraticImplicit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A cubic upper bound for the reciprocal mass of an implicit sieve block. -/

namespace OppermannP2.HalfTerminalQuadratic.Implicit

open Finset LegendreP2 FiniteSieve Cutpoints Elementary
open LegendreP2.ImplicitBlock (denom low)
open HalfJoint.ImplicitGroups (MassEdgeBound denom_le_cut_two_of_mass rounded_mass_two_of_mass)
open private denom_pos ceil_bound from LegendreP2.ImplicitBlock
open private score_nonneg excess_le from LegendreP2.Cutpoints

theorem log_one_add_le_cubic {x : ℝ} (nonnegative : 0 ≤ x) :
    Real.log (1+x) ≤ x-x^2/2+x^3/3 := by
  let f (t : ℝ) := t-t^2/2+t^3/3-Real.log (1+t)
  have differential (t : ℝ) (h : t ∈ Set.Ici (0:ℝ)) : HasDerivAt f (t^3/(1+t)) t := by
    have tp : 0 < 1+t := by have := Set.mem_Ici.mp h; linarith
    have ident := hasDerivAt_id t
    have logPart := (ident.const_add 1).log tp.ne'
    have diff := ((ident.sub ((ident.pow 2).div_const 2)).add
      ((ident.pow 3).div_const 3)).sub logPart
    convert diff using 1
    · rfl
    · norm_num [id]
      field_simp [tp.ne']
      ring
  have monotone : MonotoneOn f (Set.Ici (0:ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht => (differential t ht).continuousAt.continuousWithinAt)
      (fun t ht => (differential t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 := Set.mem_Ici.mp (interior_subset ht)
        rw [(differential t (interior_subset ht)).deriv]
        positivity)
  have initial : f 0 = 0 := by norm_num [f]
  have bound := monotone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr nonnegative) nonnegative
  rw [initial] at bound
  exact sub_nonneg.mp bound

theorem block_mass_le_cubic {u v Y : ℝ} (lower : 3200 ≤ u) (order : u ≤ v)
    (positive : 0 < Y) (cutoff : Y ≤ cut (2^25) (target v)) :
    let d := (v-u)/u
    (∑ p ∈ block u v, (1:ℝ)/p) ≤ d-d^2/2+d^3/3+1/Y := by
  dsimp only
  let d := (v-u)/u
  have upos : 0 < u := by linarith
  have vpos := upos.trans_le order
  have htarget : target u ≤ target v :=
    Real.log_le_log (div_pos upos (by norm_num)) (div_le_div_of_nonneg_right order (by norm_num))
  have logRatio : target v - target u = Real.log (1+d) := by
    simp only [target, Real.log_div vpos.ne' (by norm_num : (3200:ℝ) ≠ 0),
      Real.log_div upos.ne' (by norm_num : (3200:ℝ) ≠ 0)]
    rw [sub_sub_sub_cancel_right, ←Real.log_div vpos.ne' upos.ne']
    congr 1
    dsimp [d]
    field_simp
    ring
  have exactMass := actual_mass_between (2^25) htarget
  rw [logRatio] at exactMass
  change (∑ p ∈ block u v, (1:ℝ)/p) = _ at exactMass
  have initial := (excess_le (score_nonneg lower)).1
  have terminal := (excess_le (score_nonneg (lower.trans order))).2.trans
    (one_div_le_one_div_of_le positive cutoff)
  have logBound := log_one_add_le_cubic (div_nonneg (sub_nonneg.mpr order) upos.le)
  change (∑ p ∈ block u v, (1:ℝ)/p) ≤ d-d^2/2+d^3/3+1/Y
  linear_combination logBound + initial + terminal + exactMass

def cubicNumerator (u v : ℕ) : ℕ :=
  let d := v-u
  6*d*u^2+2*d^3-3*d^2*u

/-- Round the polynomial and the terminal overshoot upward separately. -/
def cubicHigh (Q u v : ℕ) : ℕ :=
  up (Q*cubicNumerator u v) (6*u^3) + up Q (denom v)

/-- On the sieve block widths, the rounded cubic word improves the old
linear upper word without changing the end correction. -/
theorem cubicHigh_le_high {Q u v : ℕ} (positive : 0 < u) (fit : 2*(v-u) ≤ 3*u) :
    cubicHigh Q u v ≤ LegendreP2.ImplicitBlock.high Q u v := by
  let d := v-u
  have tail : 2*d^3 ≤ 3*d^2*u := by
    convert Nat.mul_le_mul_left (d^2) fit using 1 <;> ring
  have numerator : cubicNumerator u v ≤ 6*d*u^2 := by
    change 6*d*u^2+2*d^3-3*d^2*u ≤ 6*d*u^2
    omega
  unfold cubicHigh LegendreP2.ImplicitBlock.high
  apply Nat.add_le_add_right
  apply (ceilDiv_le_iff_le_mul (by positivity : 0 < 6*u^3)).mpr
  have original : Q*d ≤ u * up (Q*d) u :=
    (ceilDiv_le_iff_le_mul positive).mp le_rfl
  calc
    Q*cubicNumerator u v ≤ Q*(6*d*u^2) := Nat.mul_le_mul_left _ numerator
    _ = (6*u^2)*(Q*d) := by ring
    _ ≤ (6*u^2)*(u*up (Q*d) u) := Nat.mul_le_mul_left _ original
    _ = (6*u^3)*up (Q*d) u := by ring

theorem rounded_mass_cubic (bound : MassEdgeBound) {Q u v : ℕ}
    (start : u=3200 ∨ 3202≤u) (gap : u+2≤v) :
    let mass := ∑ p ∈ block u v, (p:ℝ)⁻¹
    (low Q u v:ℝ) ≤ Q*mass ∧ Q*mass ≤ (cubicHigh Q u v:ℝ) := by
  refine ⟨(rounded_mass_two_of_mass (Q:=Q) bound start gap).1, ?_⟩
  let d := v-u
  have upos : 0 < (u:ℝ) := by exact_mod_cast (show 0<u by omega)
  have denominator : 0 < 6*u^3 := by
    have : 0 < u := by omega
    positivity
  have ordered : u ≤ v := by omega
  have numeratorFits : 3*d^2*u ≤ 6*d*u^2+2*d^3 := by
    have dn : 0 ≤ (d:ℝ) := by positivity
    have un : 0 ≤ (u:ℝ) := upos.le
    have factor : 0 ≤ 6*(u:ℝ)^2+2*(d:ℝ)^2-3*(d:ℝ)*u := by
      nlinarith [sq_nonneg ((d:ℝ)-u), mul_nonneg dn un]
    exact_mod_cast (sub_nonneg.mp (show 0 ≤ 6*(d:ℝ)*u^2+2*(d:ℝ)^3-3*(d:ℝ)^2*u from
      (mul_nonneg dn factor).trans_eq (by ring)))
  have rational : (Q:ℝ)*(((d:ℝ)/u)-((d:ℝ)/u)^2/2+((d:ℝ)/u)^3/3) =
      ((Q*cubicNumerator u v:ℕ):ℝ)/(6*(u:ℝ)^3) := by
    change _ = ((Q*(6*d*u^2+2*d^3-3*d^2*u):ℕ):ℝ)/_
    push_cast [Nat.cast_sub numeratorFits]
    field_simp [upos.ne']
    ring
  have mass := block_mass_le_cubic (u:=(u:ℝ)) (v:=(v:ℝ)) (Y:=(denom v:ℝ))
    (by exact_mod_cast (show 3200≤u by omega)) (by exact_mod_cast ordered)
    (by exact_mod_cast denom_pos v)
    (by exact_mod_cast denom_le_cut_two_of_mass bound (Or.inr (show 3202≤v by omega)))
  simp only [one_div] at mass
  have estimate := mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg Q : (0:ℝ)≤Q)
  rw [←Nat.cast_sub ordered] at estimate
  change _ ≤ (Q:ℝ)*(((d:ℝ)/u)-((d:ℝ)/u)^2/2+((d:ℝ)/u)^3/3+(denom v:ℝ)⁻¹) at estimate
  rw [mul_add, rational, ←div_eq_mul_inv] at estimate
  have rounded := add_le_add (ceil_bound (Q*cubicNumerator u v) _ denominator)
    (ceil_bound Q _ (denom_pos v))
  push_cast at rounded estimate
  simpa only [cubicHigh, Nat.cast_add] using estimate.trans rounded

def cubicGroup (Q top u v : ℕ) : Group :=
  let bounds := enclose Q (denom u) (low Q u v) (cubicHigh Q u v)
  ⟨label v, top/label v+1, fun j => (bounds j).1, fun j => (bounds j).2⟩

theorem cubicGroup_certified (bound : MassEdgeBound) {Q top u v : ℕ} (Qpos : 0<Q)
    (start : u=3200 ∨ 3202≤u) (gap : u+2≤v) :
    Greaves.GroupCertificate Q top (Cutpoints.block u v) (cubicGroup Q top u v) 1 := by
  have labelPos : 0<label v := by unfold label LegendreP2.ImplicitBlock.pad; omega
  have original := certified (top:=top) bound Qpos start gap
  have sums := rounded_mass_cubic (Q:=Q) bound start gap
  refine ⟨labelPos, ?_, fun p hp => (mem_filter.mp hp).2, ?_, ?_⟩
  · intro bad
    exact False.elim ((Nat.lt_mul_div_succ top labelPos).not_ge
      (by simpa [cubicGroup,Nat.mul_comm] using bad))
  · exact original.scored
  · intro j _
    simpa only [cubicGroup, one_pow, one_mul] using reciprocal_enclose (Cutpoints.block u v)
      Qpos (denom_pos u) (fun p hp => (denom_le_cut_two_of_mass bound start).trans
        (mem_Ioc.mp (mem_filter.mp hp).1).1.le) sums.1 sums.2 j

#print axioms log_one_add_le_cubic
#print axioms cubicHigh_le_high
#print axioms cubicGroup_certified

end OppermannP2.HalfTerminalQuadratic.Implicit

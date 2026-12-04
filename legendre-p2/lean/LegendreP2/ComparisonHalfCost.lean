module

public import LegendreP2.ComparisonHalfCoefficients
public import LegendreP2.ComparisonOddHarmonic

@[expose] public section

namespace LegendreP2.Comparison.Half
open Finset Real
noncomputable section
variable {D : ℕ} [NeZero D]

private theorem small {k : ℕ} (lt : 0<k) (le : k≤D) :
    ‖coeff D (k:ZMod (2*D))‖≤oddMass k/2 := by
  by_cases h : k%2=1
  · rw [oddMass,if_pos h,show 1/(k:ℝ)/2=1/(2*k) by ring]
    exact low_bound lt le
  · have ev : Even k:=Nat.even_iff.mpr (by omega)
    rw [even_zero lt (by omega) ev,oddMass,if_neg h];norm_num

/-- Only odd nonconstant frequencies contribute to the half-interval. -/
theorem cost_le (D : ℕ) [NeZero D] :
    (∑k∈range (2*D),‖coeff D (k:ZMod (2*D))‖)≤1.5+log (D:ℝ)/2 := by
  let cost (j : ℕ) := ‖coeff D (j:ZMod (2*D))‖
  let w (j : ℕ) := oddMass (j+1)/2
  have dn:=Nat.pos_of_ne_zero (NeZero.ne D)
  have first : (∑k∈range D,cost k)≤1/2+∑k∈range D,w k := by
    have le : (∑ k∈range (D-1),cost (k+1))≤∑k∈range (D-1),w k :=
      sum_le_sum fun k hk=>small (by omega) (by have:=mem_range.mp hk;omega)
    have more : (∑ k∈range (D-1),w k)≤∑k∈range D,w k :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _=>div_nonneg (oddMass_nonneg _) (by norm_num))
    have zero : cost 0=1/2:=by simp [cost,coeff_zero]
    conv_lhs=>rw [show D=D-1+1 by omega,sum_range_succ']
    change _+cost 0≤_
    linarith only [le,more,zero]
  have last : (∑ j∈range D,cost (D+j))≤∑j∈range D,w j := by
    rw [←sum_range_reflect (fun j=>cost (D+j)) D]
    apply sum_le_sum
    intro j hj
    have lt:=mem_range.mp hj
    have eq : ((D+(D-1-j):ℕ):ZMod (2*D))=-((j+1:ℕ):ZMod (2*D)) := by
      apply eq_neg_of_add_eq_zero_left
      rw [←Nat.cast_add,show D+(D-1-j)+(j+1)=2*D by omega,ZMod.natCast_self]
    change ‖coeff D _‖≤_
    rw [eq,reflected]
    exact small (by omega) (by omega)
  have mass:=odd_harmonic dn
  have sumw : (∑j∈range D,w j)=(∑j∈range D,oddMass (j+1))/2 := by rw [←Finset.sum_div]
  change (∑k∈range (2*D),cost k)≤_
  conv_lhs=>rw [two_mul,sum_range_add]
  change (∑k∈range D,cost k)+(∑j∈range D,cost (D+j))≤_
  linarith only [first,last,mass,sumw]

end
end LegendreP2.Comparison.Half

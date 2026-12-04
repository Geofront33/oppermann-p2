import OppermannP2.HalfJointImplicitGroups

/-! The width-two reciprocal-mass blocks of the terminal half-window sieve. -/

namespace OppermannP2.HalfTerminalQuadratic.Implicit

open Finset LegendreP2 FiniteSieve Cutpoints Elementary
open LegendreP2.ImplicitBlock (denom pad low high)
open HalfJoint.ImplicitGroups (MassEdgeBound denom_le_cut_two_of_mass rounded_mass_two_of_mass)
open JointDusart (locate_score_of_mass_bound)
open private denom_pos from LegendreP2.ImplicitBlock

def label (v : ℕ) : ℕ := v+pad v

def lowerLabel (u : ℕ) : ℕ := if u=3200 then u else u-pad u

def group (Q top u v : ℕ) : Group :=
  let bounds := enclose Q (denom u) (low Q u v) (high Q u v)
  ⟨label v,top/label v+1,fun j => (bounds j).1,fun j => (bounds j).2⟩

private theorem cut_location (bound : MassEdgeBound) {u : ℕ} (hu : 3202≤u) :
    edge ((u-pad u:ℕ):ℝ) < (cut (2^25) (target u):ℝ) ∧
      (cut (2^25) (target u):ℝ) ≤ edge (label u:ℕ) := by
  have padle : pad u ≤ u := by unfold pad; omega
  have lower : 3200 ≤ u-pad u := by unfold pad; omega
  have positive : 0 < u := by omega
  have span : u ≤ pad u*12000 := by unfold pad; omega
  simp only [label,Nat.cast_sub padle,Nat.cast_add]
  apply locate_score_of_mass_bound bound (by rw [←Nat.cast_sub padle]; exact_mod_cast lower)
    (by exact_mod_cast positive)
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<12000)).mpr (by exact_mod_cast span)

/-- The block's lower score is exact at the initial sentinel and one below
the nominal start at every later cut used by the finite certificate. -/
theorem lowerLabel_eq {u : ℕ} (lower : 3200 ≤ u) (upper : u ≤ 10400) :
    lowerLabel u = if u=3200 then 3200 else u-1 := by
  have one : pad u=1 := by unfold pad; omega
  rw [lowerLabel,one]
  split <;> simp_all

theorem prime_from_lowerLabel (bound : MassEdgeBound) {u v p : ℕ}
    (hu : u=3200 ∨ 3202≤u) (hp : p∈Cutpoints.block u v) : 2^(lowerLabel u) ≤ p^128 := by
  have after := (mem_Ioc.mp (mem_filter.mp hp).1).1
  suffices less : edge (lowerLabel u:ℕ) < (p:ℝ) by
    by_contra! failed
    exact less.not_ge ((scored_iff p _).mp failed.le)
  rcases hu with rfl | late
  · have start : edge 3200 = ((2^25:ℕ):ℝ) := by
      norm_num [edge,show (3200:ℝ)/128=(25:ℕ) by norm_num,Real.rpow_natCast]
    have before : cut (2^25) (target 3200) = 2^25 := by
      norm_num [target]
    change cut (2^25) (target 3200) < p at after
    rw [before] at after
    change edge 3200 < (p:ℝ)
    rw [start]
    exact_mod_cast after
  · rw [show lowerLabel u=u-pad u by unfold lowerLabel; rw [ite_eq_right (by omega)]]
    exact (cut_location bound late).1.trans (by exact_mod_cast after)

theorem certified (bound : MassEdgeBound) {Q top u v : ℕ} (hq : 0<Q)
    (hu : u=3200 ∨ 3202≤u) (gap : u+2≤v) :
    Greaves.GroupCertificate Q top (Cutpoints.block u v) (group Q top u v) 1 := by
  have lp : 0<label v := by unfold label; omega
  have vl : 3202≤v := by omega
  have sums := rounded_mass_two_of_mass bound (Q:=Q) hu gap
  refine ⟨lp,?_,fun p hp => (mem_filter.mp hp).2,?_,?_⟩
  · intro bad
    exact False.elim ((Nat.lt_mul_div_succ top lp).not_ge (by simpa [group,Nat.mul_comm] using bad))
  · intro p hp
    exact (scored_iff p _).mpr ((Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2).trans
      (cut_location bound vl).2)
  · intro j _
    simpa only [group,one_pow,one_mul] using reciprocal_enclose (Cutpoints.block u v) hq (denom_pos u)
      (fun p hp => (denom_le_cut_two_of_mass bound hu).trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
      sums.1 sums.2 j

theorem certified_of_theta (root : ExplicitPrimeEstimates.ThetaRoot) (tail : JointDusart.TailTheta)
    {Q top u v : ℕ} (hq : 0<Q) (hu : u=3200 ∨ 3202≤u) (gap : u+2≤v) :
    Greaves.GroupCertificate Q top (Cutpoints.block u v) (group Q top u v) 1 :=
  certified (JointDusart.mass_edge_of_theta root tail) hq hu gap

#print axioms prime_from_lowerLabel
#print axioms certified
#print axioms certified_of_theta

end OppermannP2.HalfTerminalQuadratic.Implicit

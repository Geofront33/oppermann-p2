import OppermannP2.Analytic.JointDusartCutpoints
import LegendreP2.ImplicitBlock
import LegendreP2.GreavesGroups
import Batteries.Tactic.OpenPrivate

/-! The actual implicit groups used by both halves of the last JOINT-BAND
regimes. The archived score-four groups start at the same reciprocal-mass
cutoff as the score-eight groups. -/

namespace OppermannP2.HalfJoint.ImplicitGroups

open Finset LegendreP2 FiniteSieve Cutpoints Elementary
open LegendreP2.ImplicitBlock (denom pad low high)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta locate_score_of_mass_bound mass_edge_of_theta)
open private denom_pos ceil_bound floor_bound nat_sub_bound from LegendreP2.ImplicitBlock

noncomputable section

abbrev MassEdgeBound : Prop :=
  ∀ {u : ℝ}, 3200 ≤ u → |Cutpoints.mass (2^25) ⌊edge u⌋₊ - target u| < 1/12001

theorem denom_le_cut_two_of_mass (bound : MassEdgeBound) {u : ℕ}
    (hu : u=3200 ∨ 3202 ≤ u) : denom u ≤ cut (2^25) (target u) := by
  rcases hu with rfl|hu
  · norm_num [denom,pad,target]
  have hp : pad u ≤ u := by unfold pad; omega
  have hl : 3200 ≤ u-pad u := by unfold pad; omega
  have h := (locate_score_of_mass_bound bound (v:=(u:ℝ)) (b:=(pad u:ℝ))
    (by exact_mod_cast hl) (by exact_mod_cast (by omega : 0 < u))
    ((div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show u ≤ pad u*12000 by unfold pad; omega)))).1
  have below : (denom u:ℝ) ≤ edge ((u:ℝ)-pad u) := by
    unfold denom edge
    push_cast
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [←Nat.cast_sub hp]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (by simpa using floor_bound (u-pad u) 128 (by decide))
  exact_mod_cast below.trans h.le

theorem rounded_mass_two_of_mass (bound : MassEdgeBound) {Q u v : ℕ}
    (hu : u=3200 ∨ 3202 ≤ u) (gap : u+2 ≤ v) :
    let mass := ∑ p ∈ block u v, (p:ℝ)⁻¹
    (low Q u v:ℝ) ≤ Q*mass ∧ Q*mass ≤ (high Q u v:ℝ) := by
  dsimp only
  have order : u ≤ v := by omega
  have vl : 3202 ≤ v := by omega
  have ul : 3200 ≤ u := by omega
  have upos : 0 < u := by omega
  let X := denom u
  let Y := denom v
  have hx : 0 < X := denom_pos u
  have hy : 0 < Y := denom_pos v
  have est := block_mass_bounds (u:=(u:ℝ)) (v:=(v:ℝ)) (X:=(X:ℝ)) (Y:=(Y:ℝ))
    (by exact_mod_cast ul) (by exact_mod_cast order) (by exact_mod_cast hx) (by exact_mod_cast hy)
    (by exact_mod_cast denom_le_cut_two_of_mass bound hu)
    (by exact_mod_cast denom_le_cut_two_of_mass bound (Or.inr vl))
  simp only [one_div] at est
  let S := ∑ p ∈ block u v, (p:ℝ)⁻¹
  have sn : 0 ≤ (Q:ℝ)*S := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun p _ => by positivity)
  change (low Q u v:ℝ) ≤ (Q:ℝ)*S ∧ (Q:ℝ)*S ≤ (high Q u v:ℝ)
  have lf := floor_bound (Q*(v-u)) u upos
  have quad := ceil_bound (Q*(v-u)^2) (2*u^2) (by positivity)
  have uf := ceil_bound (Q*(v-u)) u upos
  have lx := ceil_bound Q X hx
  have uy := ceil_bound Q Y hy
  push_cast [Nat.cast_sub order] at lf quad uf
  have enLow := mul_le_mul_of_nonneg_left est.1 (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)
  have enHigh := mul_le_mul_of_nonneg_left est.2 (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)
  have castiff : (u:ℝ)=3200 ↔ u=3200 := by exact_mod_cast Iff.rfl
  rw [if_congr castiff rfl rfl] at enLow
  change _ ≤ (Q:ℝ)*S at enLow
  change (Q:ℝ)*S ≤ _ at enHigh
  have qterm : (Q:ℝ)*(((v:ℝ)-u)/u)^2/2 = (Q:ℝ)*((v:ℝ)-u)^2/(2*(u:ℝ)^2) := by ring
  rw [mul_sub,mul_sub,←mul_div_assoc,←mul_div_assoc,qterm] at enLow
  rw [mul_add,←mul_div_assoc,←div_eq_mul_inv] at enHigh
  constructor
  · unfold low
    apply nat_sub_bound sn
    let correction := if u=3200 then 0 else up Q X
    change ((Q*(v-u)/u-up (Q*(v-u)^2) (2*u^2):ℕ):ℝ)-(correction:ℝ) ≤ (Q:ℝ)*S
    apply (sub_le_iff_le_add).mpr
    apply nat_sub_bound (add_nonneg sn (Nat.cast_nonneg _))
    dsimp [correction]
    by_cases initial : u=3200
    · simp only [ite_eq_left initial,Nat.cast_zero,add_zero,mul_zero,sub_zero] at enLow ⊢
      linear_combination lf + quad + enLow
    · simp only [ite_eq_right initial] at enLow ⊢
      rw [←div_eq_mul_inv] at enLow
      linear_combination lf + quad + enLow + lx
  · unfold high
    push_cast
    linear_combination uf + uy + enHigh

theorem denom_le_cut_of_mass (bound : MassEdgeBound) {u : ℕ}
    (hu : u=3200 ∨ 3204 ≤ u) : denom u ≤ cut (2^25) (target u) :=
  denom_le_cut_two_of_mass bound (hu.imp_right (by omega))

theorem rounded_mass_of_mass (bound : MassEdgeBound) {Q u v : ℕ}
    (hu : u=3200 ∨ 3204 ≤ u) (gap : u+4 ≤ v) :
    let mass := ∑ p ∈ block u v, (p:ℝ)⁻¹
    (low Q u v:ℝ) ≤ Q*mass ∧ Q*mass ≤ (high Q u v:ℝ) :=
  rounded_mass_two_of_mass bound (hu.imp_right (by omega)) (by omega)

def label (v : ℕ) : ℕ := 4*((v+pad v)/4+1)

def group (Q top u v : ℕ) : Group :=
  let en := enclose Q (denom u) (low Q u v) (high Q u v)
  ⟨label v, top/label v+1, fun j => (en j).1, fun j => (en j).2⟩

theorem located_of_mass (bound : MassEdgeBound) {v : ℕ} (hv : 3204 ≤ v) :
    (cut (2^25) (target v):ℝ) < edge (label v) := by
  have lower : 3200+pad v ≤ v := by unfold pad; omega
  refine (locate_score_of_mass_bound bound (v:=(v:ℝ)) (b:=(pad v:ℝ))
    ((le_sub_iff_add_le).mpr (by exact_mod_cast lower)) (by exact_mod_cast (by omega : 0 < v))
    ((div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show v ≤ pad v*12000 by unfold pad; omega)))).2.trans_lt ?_
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
  apply (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<128)).mpr
  exact_mod_cast (show v+pad v<label v by unfold label; omega)

/-- The same coefficient rule certifies the width-four and width-eight
implicit blocks, starting at the actual reciprocal-mass cutoff. -/
theorem certified_of_mass (bound : MassEdgeBound) {Q top u v : ℕ} (hq : 0 < Q)
    (hu : u=3200 ∨ 3204 ≤ u) (gap : u+4 ≤ v) :
    Greaves.GroupCertificate Q top (block u v) (group Q top u v) 1 := by
  have lp : 0 < label v := by unfold label; omega
  have vl : 3204 ≤ v := by omega
  have mass := rounded_mass_of_mass bound (Q:=Q) hu gap
  refine ⟨lp,?_,fun p hp => (mem_filter.mp hp).2,?_,?_⟩
  · intro bad
    exact False.elim ((Nat.lt_mul_div_succ top lp).not_ge (by simpa [group,Nat.mul_comm] using bad))
  · intro p hp
    exact (scored_iff p _).mpr ((Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2).trans
      (located_of_mass bound vl).le)
  · intro j _
    simpa only [group,one_pow,one_mul] using reciprocal_enclose (block u v) hq (denom_pos u)
      (fun p hp => (denom_le_cut_of_mass bound hu).trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
      mass.1 mass.2 j

theorem denom_le_cut (root : ThetaRoot) (tail : TailTheta) {u : ℕ}
    (hu : u=3200 ∨ 3204 ≤ u) : denom u ≤ cut (2^25) (target u) :=
  denom_le_cut_of_mass (mass_edge_of_theta root tail) hu

theorem rounded_mass (root : ThetaRoot) (tail : TailTheta) {Q u v : ℕ}
    (hu : u=3200 ∨ 3204 ≤ u) (gap : u+4 ≤ v) :
    let mass := ∑ p ∈ block u v, (p:ℝ)⁻¹
    (low Q u v:ℝ) ≤ Q*mass ∧ Q*mass ≤ (high Q u v:ℝ) :=
  rounded_mass_of_mass (mass_edge_of_theta root tail) hu gap

theorem located (root : ThetaRoot) (tail : TailTheta) {v : ℕ} (hv : 3204 ≤ v) :
    (cut (2^25) (target v):ℝ) < edge (label v) :=
  located_of_mass (mass_edge_of_theta root tail) hv

theorem certified (root : ThetaRoot) (tail : TailTheta) {Q top u v : ℕ} (hq : 0 < Q)
    (hu : u=3200 ∨ 3204 ≤ u) (gap : u+4 ≤ v) :
    Greaves.GroupCertificate Q top (block u v) (group Q top u v) 1 :=
  certified_of_mass (mass_edge_of_theta root tail) hq hu gap

#print axioms certified_of_mass

end
end OppermannP2.HalfJoint.ImplicitGroups

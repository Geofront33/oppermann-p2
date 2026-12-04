import OppermannP2.HalfJointImplicitInitial
import OppermannP2.HalfJointImplicitLayout
import Batteries.Tactic.OpenPrivate

/-! Read every hard column of the packed recurrence on the physical half
window. Each multiplication uses the actual prime group of its stage. -/

namespace OppermannP2.HalfJoint.ImplicitJoint

open Finset LegendreP2 FiniteSieve Joint.Packed
open Greaves (slice strideTable step_slice)
open Simd (Agrees words)
open SimdWords (digit checkedMulDiv)
open HalfGreaves.Recurrence (weighted_step hardWeight_nonneg)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta mass_edge_of_theta)
open ImplicitGroups (MassEdgeBound)
open private hardWeight_union from OppermannP2.HalfGreavesHard

set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option Elab.async false

attribute [local irreducible] roughWord

def absoluteHard : ℕ→Table
  | 0 => ImplicitSeed.masterSeed 30000 15
  | i+1 => step Grid.Q 30639 (group i) (absoluteHard i)

def hardAt (G : Geometry) (i : ℕ) : Table := slice (absoluteHard i) G.shift

theorem hardAt_zero (G : Geometry) : hardAt G 0=hardSeed G := rfl

theorem hardAt_succ (G : Geometry) (i : ℕ) :
    hardAt G (i+1)=step Grid.Q G.top (group i) (hardAt G i) := by
  have h := G.limit
  have fit : G.shift≤30639 := by unfold Geometry.shift; omega
  have span : 30639-G.shift=G.top := by unfold Geometry.shift Geometry.top; omega
  unfold hardAt
  change slice (step Grid.Q 30639 (group i) (absoluteHard i)) G.shift = _
  rw [← step_slice Grid.Q 30639 (group i) (absoluteHard i) (l:=G.shift) fit,span]

theorem prior_union (i : ℕ) : prior i ∪ block i = prior (i+1) := by
  rw [← joined i,← joined (i+1),union_assoc,medium_succ]

theorem hard_sound_of_mass (G : Geometry) (bound : MassEdgeBound) {n hi : ℕ}
    (large : 511 ≤ n) (row : InFiniteScore G.lo hi n) (left i : ℕ) :
    HardBounds Grid.Q n left G.top (prior i) (hardAt G i) := by
  induction i with
  | zero =>
    rw [hardAt_zero,show prior 0 = (2^15:ℕ).primesBelow by simp only [prior,endpoint_zero]]
    exact hard_seed_sound G large row left
  | succ i ih =>
    rw [hardAt_succ]
    have room : G.top≤30639 := by have h := G.limit; unfold Geometry.top; omega
    have cert := group_certificate_of_mass bound room i
    have result := weighted_step cert ih (by positivity) (hardWeight_nonneg _ _ _)
      (by norm_num) (by norm_num) (by decide) (fun _ hp => (Nat.mem_primesBelow.mp hp).2)
      (prior_disjoint i).symm
    simp_rw [←hardWeight_union,prior_union i] at result
    exact result

theorem hard_sound (G : Geometry) (root : ThetaRoot) (tail : TailTheta) {n hi : ℕ}
    (large : 511 ≤ n) (row : InFiniteScore G.lo hi n) (left i : ℕ) :
    HardBounds Grid.Q n left G.top (prior i) (hardAt G i) :=
  hard_sound_of_mass G (mass_edge_of_theta root tail) large row left i

theorem transition_data {s next : State} {i : ℕ}
    (h : Family.update roughWord s (group i)=some next) :
    ∃ c₁ c₂, Simd.stage words 7659 (Greaves.First.compressed (group i)) s.hard=some next.hard ∧
      checkedMulDiv Family.count s.hard.a ((group i).high 1) true=some c₁ ∧
      checkedMulDiv Family.count s.hard.a ((group i).high 2) true=some c₂ ∧
      ∀ m≤1,∀u, (Family.rule (group i) m u).run Family.count Family.coords
        (regs roughWord s next.hard c₁ c₂)=some (next.word m u) := by
  simp only [Family.update,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨after,ha,c₁,h₁,c₂,h₂,up,hu,down,hd,r,hr,t,ht,rfl⟩ := h
  refine ⟨c₁,c₂,ha,h₁,h₂,?_⟩
  intro m hm u
  interval_cases m <;> cases u
  · exact hd
  · exact hu
  · exact ht
  · exact hr

theorem packed_agrees {states : ℕ→State} (init : Family.start roughWord=some (states 0))
    {i : ℕ} (steps : ∀ j < i, Family.update roughWord (states j) (group j)=some (states (j+1))) :
    Agrees words 7659 (strideTable 4 (absoluteHard i)) (states i).hard := by
  induction i with
  | zero =>
    have same : (states 0).hard=roughWord := by
      simp only [Family.start,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at init
      obtain ⟨_,_,_,_,_,_,_,_,eq⟩ := init
      rw [←eq]
    rw [same]
    exact rough_word_agrees
  | succ i ih =>
    obtain ⟨_,_,changed,_,_,_⟩ := transition_data (steps i (by omega))
    have enough : 0<(Greaves.First.compressed (group i)).score := by
      change 0<(group i).score/4
      rw [group_score]
      have := level_min (i+1)
      omega
    have next := Simd.stage_agrees Simd.words_correct enough (ih (fun j hj=>steps j (by omega))) changed
    have projected (t : Table) : Greaves.First.projection 0 t=strideTable 4 t := by
      simp [Greaves.First.projection,Greaves.slice,strideTable]
    have agree := Greaves.SoftRows.projection_step 3564 (l:=0) (Nat.zero_le _)
      (g:=group i) ((group_score i).symm ▸ level_aligned (i+1)) (absoluteHard i)
    rw [projected,projected] at agree
    change _ = strideTable 4 (absoluteHard (i+1)) at agree
    exact Eq.mp (congrArg (fun t=>Agrees words 7659 t (states (i+1)).hard) agree) next

theorem hard_read (G : Geometry) {states : ℕ→State} (init : Family.start roughWord=some (states 0))
    {i k : ℕ} (steps : ∀ j < i, Family.update roughWord (states j) (group j)=some (states (j+1)))
    (live : 4*k ≤ G.top) :
    (hardAt G i).pos (4*k)=Int.ofNat (digit (states i).hard.a (G.offset+k)) ∧
      (hardAt G i).neg (4*k)= -(Int.ofNat (digit (states i).hard.b (G.offset+k))) :=
  shifted_read G (packed_agrees init steps) live

#print axioms hard_sound
#print axioms hard_read

end OppermannP2.HalfJoint.ImplicitJoint

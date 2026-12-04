import OppermannP2.HalfJointImplicitRule

/-! Physical meaning of every signed lane in the checked rough-15 replay. -/

namespace OppermannP2.HalfJoint.ImplicitJoint

open Finset LegendreP2 FiniteSieve Joint.Packed
open Greaves (GroupCertificate score)
open LegendreP2.Joint (actual hits)
open LegendreP2.Joint.Packed.Family (in_band)
open LegendreP2.FiniteSieve.SimdWords (digit)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta mass_edge_of_theta)
open ImplicitGroups (MassEdgeBound)

noncomputable section

set_option maxRecDepth 35000
set_option maxHeartbeats 1700000
set_option Elab.async false

noncomputable def charge : ℕ→ℕ→ℝ
  | 0,_ => 0
  | i+1,q => if q∈block i then (level (i+1):ℝ)-752 else charge i q

private theorem charge_old {i q : ℕ} (hq : q∈medium i) : charge (i+1) q=charge i q := by
  have inPrior : q∈prior i := Nat.mem_primesBelow.mpr (in_band.mp hq).2
  have disjoint := prior_disjoint i
  exact ite_eq_right (fun h => (Finset.disjoint_left.mp disjoint) inPrior h)

private theorem charge_block {i q : ℕ} (hq : q∈block i) : charge (i+1) q=(level (i+1):ℤ)-752 := by
  simp only [charge,ite_eq_left hq,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]

theorem charge_limits {i q : ℕ} (hq : q∈medium i) :
    0 ≤ charge i q ∧ charge i q ≤ (level i:ℤ)-752 := by
  induction i with
  | zero => simp [medium_zero] at hq
  | succ i ih =>
    rw [← medium_succ] at hq
    rcases mem_union.mp hq with earlier|newest
    · rw [charge_old earlier]
      obtain ⟨positive,maximal⟩ := ih earlier
      exact ⟨positive,maximal.trans (by push_cast; exact sub_le_sub_right (by exact_mod_cast level_grow i) _)⟩
    · rw [charge_block newest]
      have h := level_min (i+1)
      constructor
      · push_cast
        have hh : (1920:ℝ) ≤ level (i+1) := by exact_mod_cast h
        linarith
      · exact le_rfl

theorem charge_lower_of_mass (bound : MassEdgeBound) {i q : ℕ} (hq : q∈medium i) :
    score q-752 ≤ charge i q := by
  induction i with
  | zero => simp [medium_zero] at hq
  | succ i ih =>
    rw [← medium_succ] at hq
    rcases mem_union.mp hq with earlier|newest
    · rw [charge_old earlier]
      exact ih earlier
    · rw [charge_block newest]
      push_cast
      have inPrior : q∈prior (i+1) := Nat.mem_primesBelow.mpr (in_band.mp newest).2
      exact sub_le_sub_right (actual_score_of_mass bound inPrior).le _

theorem charge_lower (root : ThetaRoot) (tail : TailTheta) {i q : ℕ} (hq : q∈medium i) :
    score q-752 ≤ charge i q := charge_lower_of_mass (mass_edge_of_theta root tail) hq

private theorem weight_same (n left i : ℕ) (a : ℝ) :
    jointWeight n left base (medium i) (charge (i+1)) a =
      jointWeight n left base (medium i) (charge i) a := by
  funext m
  unfold jointWeight
  apply congrArg (fun z => HalfGreaves.Recurrence.hardWeight n left base m*z)
  let t := hits (medium i) m
  have eq : (∑ q ∈ t,charge (i+1) q) = ∑ q ∈ t,charge i q :=
    sum_congr rfl (fun q h => charge_old (mem_filter.mp h).1)
  unfold actual
  change (if t.card=0 then 1 else 0)*a+(if t.card=1 then ∑q∈t,charge (i+1) q else 0)=
    (if t.card=0 then 1 else 0)*a+(if t.card=1 then ∑q∈t,charge i q else 0)
  rw [eq]

/-- Replay the checked packed transitions on the two translated half tents
using the actual endpoint of each prime block. -/
theorem state_sound_of_mass (G : Geometry) (bound : MassEdgeBound) {n hi : ℕ} (large : 511 ≤ n)
    (row : InFiniteScore G.lo hi n) (left : ℕ) {states : ℕ → State}
    (init : Family.start roughWord = some (states 0)) {i : ℕ}
    (steps : ∀ j < i, Family.update roughWord (states j) (group j) = some (states (j+1))) :
    ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left G.top G.masterY (-752) base (medium i)
      (charge i) (level i) (channels G (states i)) := by
  have baseOK : HardBounds Grid.Q n left G.top base (hardAt G 0) :=
    hard_seed_sound G large row left
  induction i with
  | zero =>
    rw [medium_zero]
    exact signed_seed_sound G large row left init (charge 0)
  | succ i ih =>
    have earlier : ∀ j < i, Family.update roughWord (states j) (group j) = some (states (j+1)) :=
      fun j hj => steps j (by omega)
    have old := ih earlier
    have old' : ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left G.top G.masterY (-752) base (medium i)
        (charge (i+1)) (level i) (channels G (states i)) := by
      intro d s m grid dp live mcap anchor cap cop u
      rw [weight_same]
      exact old d s m grid dp live mcap anchor cap cop u
    obtain ⟨c₁,c₂,_,h₁,h₂,columns⟩ := transition_data (i:=i) (steps i (by omega))
    have beforeOK : HardBounds Grid.Q n left G.top (base∪medium i) (hardAt G i) := by
      rw [joined]
      exact hard_sound_of_mass G bound large row left i
    have afterOK : HardBounds Grid.Q n left G.top (base∪(medium i∪block i)) (hardAt G (i+1)) := by
      rw [medium_succ,joined]
      exact hard_sound_of_mass G bound large row left (i+1)
    have cert := group_certificate_of_mass bound (top:=G.top) (by have h := G.limit; unfold Geometry.top; omega) i
    have dis : Disjoint (base∪medium i) (block i) := by
      rw [joined]
      exact prior_disjoint i
    have beforeRead (k : ℕ) (live : 4*k ≤ G.top) := hard_read G init earlier live
    have oldWeight (q : ℕ) (hq : q∈medium i) : 0 ≤ charge (i+1) q ∧
        charge (i+1) q ≤ (level (i+1):ℤ)-752 := by
      have newmem : q ∈ medium (i+1) := by rw [← medium_succ]; exact mem_union_left _ hq
      exact charge_limits newmem
    have newWeight (q : ℕ) (hq : q∈block i) : charge (i+1) q=(level (i+1):ℤ)-752 := by
      exact charge_block hq
    intro d s m atGrid pos live mcap anchor cap cop up
    obtain ⟨lane,rfl⟩ := atGrid
    rw [← medium_succ] at cop ⊢
    have stored : channels G (states (i+1)) m (4*lane) up =
        view ((states (i+1)).word m up) (G.offset+lane) := by
      unfold channels
      rw [Nat.mul_div_cancel_left _ (by decide)]
    have words := Expr.run_get _ _ (G.count_live live) (Family.coords_get (G.count_live live)) (columns m mcap up)
    rw [stored,words]
    have readBase : (hardAt G 0).pos (4*lane)=digit roughWord.a (G.offset+lane) ∧
        (hardAt G 0).neg (4*lane)= -(digit roughWord.b (G.offset+lane):ℤ) := by
      rw [hardAt_zero]
      exact hard_seed_read G live
    exact rule_sound G (baseW:=roughWord) cert (fun q h => (Nat.mem_primesBelow.mp ((joined i) ▸ h)).2)
      dis oldWeight newWeight old' baseOK beforeOK afterOK
      readBase (hard_read G init steps live) beforeRead h₁ h₂ pos live anchor cap cop mcap up

theorem state_sound (G : Geometry) (root : ThetaRoot) (tail : TailTheta) {n hi : ℕ} (large : 511 ≤ n)
    (row : InFiniteScore G.lo hi n) (left : ℕ) {states : ℕ → State}
    (init : Family.start roughWord = some (states 0)) {i : ℕ}
    (steps : ∀ j < i, Family.update roughWord (states j) (group j) = some (states (j+1))) :
    ClampedBoundsOn (fun s => 4 ∣ s) Grid.Q n left G.top G.masterY (-752) base (medium i)
      (charge i) (level i) (channels G (states i)) :=
  state_sound_of_mass G (mass_edge_of_theta root tail) large row left init steps

#print axioms state_sound_of_mass

end
end OppermannP2.HalfJoint.ImplicitJoint

import OppermannP2.HalfTerminalQuadraticSimpleRebate

/-! The same ordinary hard and marked sieve works for any certified partition.
The numerical replay has no dependence on the score rows on which it is read. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Greaves (GroupCertificate)
open LegendreP2.Joint (hits)
open SieveMass (halfInterval)
open private lt_edge from LegendreP2.JointWindow

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

structure OrdinaryPlan where
  count : ℕ
  group : ℕ → Group
  block : ℕ → Finset ℕ
  priorAt : ℕ → Finset ℕ
  level : ℕ → ℕ
  hitCap : ℕ → ℕ
  prior_zero : priorAt 0 = (5793:ℕ).primesBelow
  prior_succ : ∀ j, priorAt j ∪ block j = priorAt (j+1)
  disjoint : ∀ j, Disjoint (priorAt j) (block j)
  certified : ∀ j, GroupCertificate Grid.Q terminalHigh (block j) (group j) 1
  complete : ∀ j, (group j).size*(group j).score ≤ terminalHigh → (block j).card = (group j).size
  score_succ : ∀ j, (group j).score = level (j+1)
  level_zero : level 0 = 0
  min_level : 800 ≤ level 1
  max_level : level count ≤ 14952
  level_mono : Monotone level
  hitCap_pos : ∀ {j}, j < count → 0 < hitCap j
  hits_le : ∀ {n A lo hi m j}, j < count → InFiniteScore lo hi n → hi ≤ 31296 →
    (A=n^2 ∨ A=n*(n+1)) → m∈halfInterval n A → (hits (block j) m).card ≤ hitCap j

namespace OrdinaryPlan

variable (plan : OrdinaryPlan)

theorem prior_mono : Monotone plan.priorAt := by
  apply monotone_nat_of_le_succ
  intro j
  rw [←plan.prior_succ j]
  exact subset_union_left

theorem block_disjoint {i j : ℕ} (ordered : i < j) : Disjoint (plan.block i) (plan.block j) := by
  have added : plan.block i ⊆ plan.priorAt (i+1) := by
    rw [←plan.prior_succ i]
    exact subset_union_right
  exact (plan.disjoint j).mono_left (added.trans (plan.prior_mono ordered))

def markedAt (j : ℕ) : Finset ℕ := plan.priorAt j \ plan.priorAt 0

@[simp] theorem marked_zero : plan.markedAt 0 = ∅ := by simp [markedAt]

theorem marked_union (j : ℕ) : plan.priorAt 0 ∪ plan.markedAt j = plan.priorAt j := by
  ext p
  have included (h : p∈plan.priorAt 0) : p∈plan.priorAt j := plan.prior_mono (Nat.zero_le j) h
  simp only [markedAt, mem_union, mem_sdiff]
  tauto

theorem marked_succ (j : ℕ) : plan.markedAt j ∪ plan.block j = plan.markedAt (j+1) := by
  ext p
  have outside (hp : p∈plan.block j) : p∉plan.priorAt 0 :=
    fun old => (disjoint_left.mp (plan.disjoint j)) (plan.prior_mono (Nat.zero_le j) old) hp
  rw [markedAt, markedAt, ←plan.prior_succ j]
  simp only [mem_union, mem_sdiff]
  tauto

theorem enters_before {j p : ℕ} (present : p∈plan.markedAt j) : ∃ i<j, p∈plan.block i := by
  induction j with
  | zero => simp at present
  | succ j ih =>
    rw [←plan.marked_succ j, mem_union] at present
    obtain early | added := present
    · obtain ⟨i, before, member⟩ := ih early
      exact ⟨i, before.trans (Nat.lt_succ_self j),member⟩
    · exact ⟨j, Nat.lt_succ_self j, added⟩

noncomputable def weight (p : ℕ) : ℝ := by
  classical
  exact if h : ∃ i : Fin plan.count, p∈plan.block i.val then ((plan.group (Classical.choose h).val).score-800:ℕ)
    else 0

theorem weight_on_block {i p : ℕ} (within : i<plan.count) (member : p∈plan.block i) :
    plan.weight p = ((plan.group i).score-800:ℕ) := by
  classical
  have found : ∃ i : Fin plan.count, p∈plan.block i.val := ⟨⟨i, within⟩, member⟩
  unfold weight
  rw [dite_eq_left found]
  have picked := Classical.choose_spec found
  have same : (Classical.choose found).val = i := by
    rcases lt_trichotomy (Classical.choose found).val i with earlier | equal | later
    · exact False.elim ((disjoint_left.mp (plan.block_disjoint earlier)) picked member)
    · exact equal
    · exact False.elim ((disjoint_left.mp (plan.block_disjoint later)) member picked)
  rw [same]

theorem weight_bounds {j p : ℕ} (within : j≤plan.count) (member : p∈plan.markedAt j) :
    0 ≤ plan.weight p ∧ plan.weight p ≤ ((plan.level j-800:ℕ):ℝ) := by
  obtain ⟨i, before, added⟩ := plan.enters_before member
  rw [plan.weight_on_block (before.trans_le within) added, plan.score_succ]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.sub_le_sub_right (plan.level_mono before) 800⟩

theorem prior_prime {j p : ℕ} (member : p∈plan.priorAt j) : p.Prime := by
  induction j with
  | zero =>
    rw [plan.prior_zero] at member
    exact (Nat.mem_primesBelow.mp member).2
  | succ j ih =>
    rw [←plan.prior_succ j, mem_union] at member
    exact member.elim ih ((plan.certified j).primes p)

theorem marks_at {j p : ℕ} (within : j≤plan.count) (member : p∈plan.markedAt j) :
    p.Prime ∧ Greaves.score p<(plan.level j:ℝ) ∧ Greaves.score p-800≤plan.weight p := by
  obtain ⟨i, before, added⟩ := plan.enters_before member
  have prime := (plan.certified i).primes p added
  have large : p≠2 := by
    intro eq
    subst p
    have outside := (mem_sdiff.mp member).2
    rw [plan.prior_zero] at outside
    exact outside (by decide)
  have power := (plan.certified i).scored p added
  have strict : p^128<2^(plan.group i).score := by
    apply lt_of_le_of_ne power
    intro eq
    have divides : p∣2^(plan.group i).score := eq ▸ dvd_pow_self p (by decide : 128≠0)
    exact large ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow divides))
  have bucket := (Nat.log2_lt (pow_ne_zero _ prime.ne_zero)).mpr strict
  have score := (lt_edge prime _).mpr ((BuchstabTwoCut.score_lt_edge prime).mp bucket)
  have ordered := plan.level_mono (show i+1≤j by omega)
  have rebate : 800≤(plan.group i).score := by
    rw [plan.score_succ]
    exact plan.min_level.trans (plan.level_mono (show 1 ≤ i+1 by omega))
  refine ⟨prime, score.trans_le ?_, ?_⟩
  · rw [plan.score_succ]
    exact_mod_cast ordered
  · rw [plan.weight_on_block (before.trans_le within) added, Nat.cast_sub rebate]
    simpa only [Nat.cast_ofNat] using sub_le_sub_right score.le (800:ℝ)

abbrev State (n A lo j : ℕ) (words : TerminalWords) : Prop :=
  Rebate.Sound 400 Grid.Q n A lo (plan.level j) (decide (j=0))
    (plan.priorAt 0) (plan.markedAt j) plan.weight words

/-- The certified ordinary step uses only the current block, its hit cap,
and the existing hard and marked bounds. -/
theorem step_sound {n A lo hi j : ℕ} {old : TerminalWords} {base : Table}
    (within : j<plan.count) (band : InFiniteScore lo hi n) (scope : hi≤31296)
    (side : A=n^2 ∨ A=n*(n+1)) (before : plan.State n A lo j old)
    (baseBound : ∀ {d s}, TerminalCell lo (plan.priorAt 0) d s → hardMass Grid.Q n A d (plan.priorAt 0) ≤ base.pos s) :
    plan.State n A lo (j+1)
      (Rebate.advanceOrdinaryTwo 400 old base (decide (j=0)) Grid.Q
        (plan.level j) (plan.level j-800) (plan.hitCap j) (plan.group j)) := by
  have disjoint : Disjoint (plan.priorAt 0∪plan.markedAt j) (plan.block j) := by
    rw [plan.marked_union]
    exact plan.disjoint j
  have primes (p : ℕ) (member : p∈plan.priorAt 0∪plan.markedAt j) : p.Prime := by
    rw [plan.marked_union] at member
    exact plan.prior_prime member
  have next : plan.level j≤(plan.group j).score := by
    rw [plan.score_succ]
    exact plan.level_mono (Nat.le_succ j)
  have start : decide (j=0)=true ∨ 0<plan.level j := by
    by_cases zero : j=0
    · exact Or.inl (by simp [zero])
    · exact Or.inr ((by decide : 0<800).trans_le
        (plan.min_level.trans (plan.level_mono (by omega : 1≤j))))
  have enough : 800≤(plan.group j).score := by
    rw [plan.score_succ]
    exact plan.min_level.trans (plan.level_mono (by omega : 1≤j+1))
  have bounds := Rebate.advance_sound (trim:=400) (previousWeight:=plan.level j-800)
    (by decide) before (plan.certified j) (by decide) (plan.hitCap_pos within)
    disjoint primes next start enough (plan.complete j) (fun _ h => plan.weight_bounds within.le h)
    (Nat.sub_le_sub_right next 800) (fun _ h => plan.weight_on_block within h)
    (fun _ h => plan.hits_le within band scope side h) base baseBound
  have hard {d s : ℕ} (cell : TerminalCell lo (plan.priorAt 0∪(plan.markedAt j∪plan.block j)) d s) :
      hardMass Grid.Q n A d (plan.priorAt 0∪(plan.markedAt j∪plan.block j)) ≤
        (FiniteSieve.step Grid.Q terminalHigh (plan.group j) old.hard).pos s ∧
      -hardMass Grid.Q n A d (plan.priorAt 0∪(plan.markedAt j∪plan.block j)) ≤
        (FiniteSieve.step Grid.Q terminalHigh (plan.group j) old.hard).neg s := by
    rw [←union_assoc] at cell ⊢
    exact terminal_hard_step_sound (by decide : 0<Grid.Q) (plan.certified j) disjoint primes cell
      old.hard (fun c => before.hard c)
  have weights (p : ℕ) (member : p∈plan.markedAt j∪plan.block j) :
      0 ≤ plan.weight p ∧ plan.weight p ≤ ((plan.group j).score-2*400:ℕ) := by
    rw [plan.marked_succ] at member
    simpa only [plan.score_succ, show 2*400=800 by rfl] using plan.weight_bounds within member
  have result := Rebate.advanceOrdinaryTwo_sound bounds hard baseBound weights
  simpa only [State, plan.marked_succ, plan.score_succ, Nat.succ_ne_zero, decide_false] using result

def replay (plan : OrdinaryPlan) (base : Table) : ℕ → TerminalWords
  | 0 => Rebate.seed 400 base
  | j+1 => Rebate.advanceOrdinaryTwo 400 (replay plan base j) base (decide (j=0)) Grid.Q
      (plan.level j) (plan.level j-800) (plan.hitCap j) (plan.group j)

/-- A single induction closes the physical sieve on all rows and stages. -/
theorem replay_sound {n A lo hi j : ℕ} {base : Table}
    (within : j≤plan.count) (band : InFiniteScore lo hi n) (scope : hi≤31296)
    (side : A=n^2 ∨ A=n*(n+1))
    (baseBound : ∀ {d s}, TerminalCell lo (plan.priorAt 0) d s →
      hardMass Grid.Q n A d (plan.priorAt 0) ≤ base.pos s ∧
        -hardMass Grid.Q n A d (plan.priorAt 0) ≤ base.neg s) :
    plan.State n A lo j (plan.replay base j) := by
  induction j with
  | zero =>
    simpa only [State, plan.level_zero, plan.marked_zero, replay, decide_true] using
      Rebate.seed_sound plan.weight base (fun c => baseBound c)
  | succ j ih =>
    exact plan.step_sound within band scope side (ih (Nat.le_of_succ_le within)) (fun c => (baseBound c).1)

/-- A readable integer price bounds the actual fee on either half-window. -/
theorem quote_of_readable {n A lo hi j p offset fee : ℕ} {words : TerminalWords}
    (lower : 29504 ≤ lo) (order : lo ≤ hi) (upper : hi ≤ 31296)
    (prime : p.Prime) (rough : 5793 ≤ p) (last : (p:ℝ) < Cutpoints.edge (hi-400:ℕ))
    (within : j ≤ plan.count) (before : plan.level j ≤ smallScore p)
    (readable : feeAddress lo (smallScore p) offset ≤ terminalHigh)
    (physical : plan.State n A lo j words)
    (offer : rawOffer words (feeAddress lo (smallScore p) offset) (hi-lo+offset) ≤ ((hi-400)*fee:ℕ)) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*HalfJoint.localFee n A p 5793 (2*hi:ℕ) (hi-400:ℕ)/(hi-400:ℕ) ≤ fee := by
  have levelFit := (plan.level_mono within).trans plan.max_level
  unfold State at physical
  rw [plan.prior_zero] at physical
  exact Rebate.quote_of_readable_words_of_pair_room lower order (by omega) (by decide) prime rough last
    before (by omega) readable (fun _ => plan.marks_at within) physical
    (Rebate.rounded_le_of_raw (by omega) offer)

end OrdinaryPlan

#print axioms OrdinaryPlan.marks_at
#print axioms OrdinaryPlan.replay_sound
#print axioms OrdinaryPlan.quote_of_readable

end OppermannP2.HalfTerminalQuadratic

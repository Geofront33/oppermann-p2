import OppermannP2.HalfTerminalQuadraticCoarseCubicSchedule
import OppermannP2.HalfTerminalQuadraticOrdinaryPlan
import OppermannP2.HalfTerminalQuadraticRebate800Active

/-! Instantiate the ordinary terminal sieve for the coarse cubic schedule. -/

namespace OppermannP2.HalfTerminalQuadratic.CoarseCubicSchedule

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Cutpoints (edge)
open Greaves (GroupCertificate)
open MarkBuckets (bucket)
open LegendreP2.Joint (hits)
open SieveMass (halfInterval)
open private score_members from OppermannP2.HalfTerminalQuadraticRowCost
open private middle_cuts implicit_start from OppermannP2.HalfTerminalQuadraticCoarseCubicSchedule

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

theorem prior_zero : priorAt 0 = (5793:ℕ).primesBelow := HardReplay.cutoff_eq

theorem group_certificate (j : ℕ) : GroupCertificate Grid.Q terminalHigh (block j) (group j) 1 :=
  certified verified_joint_mass_edge j

private theorem terminal_complete {j : ℕ} (used : (group j).size*(group j).score ≤ terminalHigh) :
    (block j).card = (group j).size := by
  by_cases bank : j<928
  · exact bank_size bank
  · have exactGroup : group j = Implicit.cubicGroup Grid.Q terminalHigh (cutAt j) (cutAt (j+1)) := by
      simp [group, bank, show ¬ j<832 by omega, top, terminalHigh]
    rw [exactGroup] at used
    have score := (group_certificate j).score_pos
    rw [exactGroup] at score
    change 0 < Implicit.label (cutAt (j+1)) at score
    exact False.elim ((Nat.lt_mul_div_succ terminalHigh score).not_ge
      (by simpa [Implicit.cubicGroup, Nat.mul_comm] using used))

private theorem bucket_right_mono {a b c : ℕ} (ordered : b ≤ c) : bucket a b ⊆ bucket a c := by
  have edge_le : edge b ≤ edge c := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast ordered) (by norm_num))
  intro p used
  obtain ⟨range,prime,low,high⟩ := mem_filter.mp used
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp range).trans_le
    (Nat.succ_le_succ (Nat.floor_mono edge_le))), prime, low, high.trans_le edge_le⟩

private theorem unit_bucket_nonempty {k : ℕ} (lower : 1600 ≤ k) (upper : k < 2816) :
    0 < (bucket k (k+1)).card := by
  let j := k-1600
  have present : 0 < (Rebate800Schedule.group j).size := by
    have h := (Rebate800Initial.ordinary_active (j+1)).resolve_left (by omega)
    simpa only [Nat.add_sub_cancel_right] using h
  rw [Rebate800Initial.exact_group (by dsimp [j]; omega), HardReplay.group,
    show 1600+j=k by dsimp [j]; omega] at present
  simpa only [Greaves.First.cell, Greaves.First.Descriptor.group, Greaves.Bank.numbers_eq (a:=k)
    (show k+1 ≤ 2816 by omega)] using present

/-- The coarsening keeps the leftmost checked unit bin in each early block. -/
theorem group_size_pos (j : ℕ) : 0 < (group j).size := by
  by_cases early : j<832
  · have cut_lower : 1600 ≤ cutAt j := by unfold cutAt; split_ifs <;> omega
    have cut_upper : cutAt j < 2816 := by unfold cutAt; split_ifs <;> omega
    have step : cutAt j+1 ≤ cutAt (j+1) := by
      have advance := cut_step j
      split_ifs at advance <;> omega
    rw [←bank_size (by omega : j<928), block, ite_eq_left (by omega : j<928)]
    exact (unit_bucket_nonempty cut_lower cut_upper).trans_le (card_le_card (bucket_right_mono step))
  by_cases bank : j<928
  · rw [←bank_size bank, block, ite_eq_left bank, middle_cuts (by omega : 832≤j) bank.le,
      middle_cuts (j:=j+1) (by omega) (by omega), show j+1-832=j-832+1 by omega,
      NarrowReplay.middle_group_size (by omega)]
    have old := (Rebate800Initial.ordinary_active (j+384+1)).resolve_left (by omega)
    simpa only [Rebate800Schedule.group, ite_eq_left (show j+384<1312 by omega),
      CompressedSchedule.group, ite_eq_right (show ¬ j+384<1216 by omega),
      Nat.add_sub_cancel_right, show j+384-1216=j-832 by omega] using old
  · simp [group, early, bank, Implicit.cubicGroup]

def minScore (j : ℕ) : ℕ := if j<928 then cutAt j else Implicit.lowerLabel (cutAt j)

def hitCap (j : ℕ) : ℕ :=
  if j<928 then min (2*31296/minScore j) (group j).size else 2*31296/minScore j

private theorem minScore_pos (j : ℕ) : 0 < minScore j := by
  unfold minScore Implicit.lowerLabel cutAt ImplicitBlock.pad
  split_ifs <;> omega

theorem hits_le {n A lo hi m j : ℕ} (band : InFiniteScore lo hi n) (scope : hi≤31296)
    (side : A=n^2 ∨ A=n*(n+1)) (member : m∈halfInterval n A) :
    (hits (block j) m).card ≤ hitCap j := by
  have lower (p : ℕ) (inside : p∈block j) : 2^(minScore j) ≤ p^128 := by
    by_cases bank : j<928
    · simpa only [minScore, ite_eq_left bank] using
        (Nat.le_log2 (pow_ne_zero 128 ((group_certificate j).primes p inside).ne_zero)).mp
          (score_members.mp (by simpa only [block, ite_eq_left bank] using inside)).2.1
    · simpa only [minScore, ite_eq_right bank] using
        Implicit.prime_from_lowerLabel verified_joint_mass_edge (implicit_start (by omega))
          (by simpa only [block, ite_eq_right bank] using inside)
  have bound := hit_limit band scope side member (minScore_pos j) (group_certificate j).primes lower
  by_cases bank : j<928
  · rw [hitCap, ite_eq_left bank]
    exact le_min bound ((card_le_card (filter_subset _ _)).trans_eq (bank_size bank))
  · simpa only [hitCap, ite_eq_right bank] using bound

private theorem hitCap_pos {j : ℕ} (cutFit : cutAt j ≤ 2*31296) : 0 < hitCap j := by
  have minFit : minScore j ≤ cutAt j := by unfold minScore Implicit.lowerLabel; split_ifs <;> omega
  have hits : 0 < 2*31296/minScore j :=
    Nat.div_pos (by omega : minScore j ≤ 2*31296) (minScore_pos j)
  unfold hitCap
  split
  · exact lt_min hits (group_size_pos j)
  · exact hits

/-- Reuse the certified sieve recurrence through any cut that satisfies the pair budget. -/
noncomputable def ordinaryPlanThrough (steps : ℕ) (fit : level steps ≤ 14952) : OrdinaryPlan where
  count := steps
  group := group
  block := block
  priorAt := priorAt
  level := level
  hitCap := hitCap
  prior_zero := prior_zero
  prior_succ := priorAt_union
  disjoint := priorAt_disjoint
  certified := group_certificate
  complete := fun _ => terminal_complete
  score_succ := group_score
  level_zero := by decide
  min_level := by decide
  max_level := fit
  level_mono := level_mono
  hitCap_pos := by
    intro j within
    have nextCut : cutAt (j+1) ≤ level (j+1) := by
      rw [level, ite_eq_right (by omega : j+1 ≠ 0)]
      split
      · rfl
      · exact Nat.le_add_right _ _
    have upper := (cutAt_mono (Nat.le_succ j)).trans
      (nextCut.trans ((level_mono within).trans fit))
    exact hitCap_pos (by omega)
  hits_le := fun _ => hits_le

noncomputable def ordinaryPlan : OrdinaryPlan := ordinaryPlanThrough count (by decide)

noncomputable def extendedPlan : OrdinaryPlan := ordinaryPlanThrough extendedCount (by decide)

noncomputable def ordinaryReplay : ℕ → TerminalWords :=
  ordinaryPlan.replay Rebate800Initial.hard

/-- Certify the ordinary replay for the entire coarse cubic schedule.
Only the numerical readout and final budgets remain to instantiate. -/
theorem ordinaryReplayThrough_sound {n A lo hi j : ℕ} {stages : ℕ}
    (fit : level stages ≤ 14952) (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1))
    (within : j ≤ stages) :
    (ordinaryPlanThrough stages fit).State n A lo j
      ((ordinaryPlanThrough stages fit).replay Rebate800Initial.hard j) := by
  let plan := ordinaryPlanThrough stages fit
  have same : plan.priorAt 0 = Rebate800Schedule.priorAt 0 :=
    plan.prior_zero.trans Rebate800Schedule.priorAt_zero.symm
  apply plan.replay_sound within band scope side
  intro d s cell
  rw [same] at cell ⊢
  exact Rebate800Initial.base_bounds large fits band cell

theorem ordinaryReplay_sound {n A lo hi j : ℕ} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1))
    (within : j≤count) : ordinaryPlan.State n A lo j (ordinaryReplay j) :=
  ordinaryReplayThrough_sound (by decide) large fits band scope side within

theorem extendedReplay_sound {n A lo hi j : ℕ} (large : 2^60≤n) (fits : lo≤33536)
    (band : InFiniteScore lo hi n) (scope : hi≤31296) (side : A=n^2 ∨ A=n*(n+1))
    (within : j≤extendedCount) :
    extendedPlan.State n A lo j (extendedPlan.replay Rebate800Initial.hard j) :=
  ordinaryReplayThrough_sound (by decide) large fits band scope side within

theorem cut_eq_original {j : ℕ} (within : j≤448) : cutAt j = Rebate800Schedule.cutAt j := by
  simp only [cutAt, Rebate800Schedule.cutAt, ite_eq_left within, ite_eq_left (show j≤1216 by omega)]

theorem level_eq_original {j : ℕ} (within : j≤448) : level j = Rebate800Schedule.level j := by
  simp only [level, Rebate800Schedule.level, ite_eq_left (show j≤928 by omega),
    ite_eq_left (show j≤1312 by omega), cut_eq_original within]

theorem group_eq_original {j : ℕ} (within : j<448) : group j = Rebate800Schedule.group j := by
  rw [Rebate800Initial.exact_group (by omega), group, ite_eq_left (show j<832 by omega),
    HardReplay.group]
  rw [show cutAt j=1600+j by simp [cutAt, within.le],
    show cutAt (j+1)=1600+j+1 by simp [cutAt, within, Nat.add_assoc]]

private theorem hitCap_eq_original {j : ℕ} (within : j<448) : hitCap j = Rebate800Schedule.hitCap j := by
  simp only [hitCap, Rebate800Schedule.hitCap, minScore, Rebate800Schedule.minScore,
    ite_eq_left (show j<928 by omega), ite_eq_left (show j<1312 by omega), group_eq_original within,
    cut_eq_original within.le]

/-- Every computation through cut 2048 can be reused after changing the
remaining groups. The two replays have identical words in this prefix. -/
theorem ordinaryReplay_eq_original {j : ℕ} (within : j≤448) :
    ordinaryReplay j = Rebate800Initial.ordinaryReplay j := by
  induction j with
  | zero => rw [Rebate800Initial.ordinaryReplay.eq_1]; rfl
  | succ j ih =>
    have early : j < 448 := within
    have latest : Rebate800Schedule.recordedStage j = j :=
      Nat.findGreatest_eq (Rebate800Initial.ordinary_active j)
    rw [Rebate800Initial.ordinaryReplay.eq_2, latest]
    change Rebate.advanceOrdinaryTwo 400 (ordinaryReplay j) Rebate800Initial.hard (decide (j=0))
      Grid.Q (level j) (level j-800) (hitCap j) (group j) = _
    rw [ih early.le, level_eq_original early.le, group_eq_original early, hitCap_eq_original early]

private theorem sound_congr_weight {n A lo level : ℕ} {initial : Bool} {base P : Finset ℕ}
    {w v : ℕ → ℝ} {words : TerminalWords} (same : ∀ p∈P, w p = v p) :
    Rebate.Sound 400 Grid.Q n A lo level initial base P w words ↔
      Rebate.Sound 400 Grid.Q n A lo level initial base P v words := by
  have congrWeight (r : ℝ) : jointWeight n A base P w r = jointWeight n A base P v r := by
    funext m
    unfold jointWeight LegendreP2.Joint.actual LegendreP2.Joint.singleWeight
    have weights : (∑ p∈hits P m, w p) = ∑ p∈hits P m, v p :=
      sum_congr rfl (fun p included => same p (mem_filter.mp included).1)
    rw [weights]
  exact ⟨fun s => ⟨s.hard, fun c fits valid up => by rw [←congrWeight]; exact s.marked c fits valid up⟩,
    fun s => ⟨s.hard, fun c fits valid up => by rw [congrWeight]; exact s.marked c fits valid up⟩⟩

/-- Bounds from archived marked states also transport through cut 2048.
Only weights on the already marked primes enter the assertion. -/
theorem state_iff_original {n A lo j : ℕ} {words : TerminalWords} (within : j≤448) :
    ordinaryPlan.State n A lo j words ↔ Rebate800Schedule.State n A lo j words := by
  have latest : Rebate800Schedule.recordedStage j = j :=
    Nat.findGreatest_eq (Rebate800Initial.ordinary_active j)
  have base : ordinaryPlan.priorAt 0 = Rebate800Schedule.priorAt 0 :=
    ordinaryPlan.prior_zero.trans Rebate800Schedule.priorAt_zero.symm
  have samePrior : ordinaryPlan.priorAt j = Rebate800Schedule.priorAt j := by
    change priorAt j = Rebate800Schedule.priorAt j
    simp only [priorAt, Rebate800Schedule.priorAt, ite_eq_left (show j<928 by omega),
      ite_eq_left (show j<1312 by omega), cut_eq_original within]
  have marks : ordinaryPlan.markedAt j = Rebate800Schedule.markedAt j := by
    simp only [OrdinaryPlan.markedAt, Rebate800Schedule.markedAt, samePrior, base]
  unfold OrdinaryPlan.State Rebate800Schedule.State
  rw [latest, base, marks]
  change Rebate.Sound 400 Grid.Q n A lo (level j) (decide (j=0))
    (Rebate800Schedule.priorAt 0) (Rebate800Schedule.markedAt j) ordinaryPlan.weight words ↔ _
  rw [level_eq_original within]
  apply sound_congr_weight
  intro p mem
  obtain ⟨i, before, entered⟩ := Rebate800Schedule.enters_before (mem_sdiff.mp mem).1 (mem_sdiff.mp mem).2
  have early : i<448 := before.trans_le within
  have sameBlock : ordinaryPlan.block i = Rebate800Schedule.block i := by
    change block i = Rebate800Schedule.block i
    simp only [block, Rebate800Schedule.block, ite_eq_left (show i<928 by omega),
      ite_eq_left (show i<1312 by omega), cut_eq_original early.le, cut_eq_original early]
  have newEntered : p∈ordinaryPlan.block i := sameBlock.symm ▸ entered
  rw [ordinaryPlan.weight_on_block (by change i<count; unfold count; omega) newEntered,
    Rebate800Schedule.weight_on_block (by unfold Rebate800Schedule.count; omega) entered]
  have sameGroup : ordinaryPlan.group i = Rebate800Schedule.group i := group_eq_original early
  rw [sameGroup]

#print axioms group_size_pos
#print axioms ordinaryReplayThrough_sound
#print axioms extendedReplay_sound
#print axioms ordinaryReplay_sound
#print axioms ordinaryReplay_eq_original
#print axioms state_iff_original

end OppermannP2.HalfTerminalQuadratic.CoarseCubicSchedule

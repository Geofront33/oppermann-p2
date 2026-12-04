import OppermannP2.HalfTerminalQuadraticCoarseCubicReplay

/-! Extend the stock proof from its archived endpoint. Four late stock cuts
form one analytic group, so their endpoints and prime sets are inherited. -/

namespace OppermannP2.HalfTerminalQuadratic.StockContinuation

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Greaves (GroupCertificate)
open LegendreP2.Joint (hits)
open private bank_block implicit_start from OppermannP2.HalfTerminalQuadraticRebate800Schedule
open private bank_card from OppermannP2.HalfTerminalQuadraticCompressedSchedule
open private sound_congr_weight from OppermannP2.HalfTerminalQuadraticCoarseCubicReplay

set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

abbrev seam : ℕ := Rebate800Schedule.count
abbrev count : ℕ := 2686

def stockIndex (j : ℕ) : ℕ := if j ≤ 2522 then j else 2522+4*(j-2522)

private theorem index_mono : Monotone stockIndex := by
  intro a b order
  unfold stockIndex
  split_ifs <;> omega

private theorem index_small {j : ℕ} (within : j ≤ 2522) : stockIndex j = j := ite_eq_left within

private theorem index_big {j : ℕ} (late : 2522 ≤ j) : stockIndex j = 2522+4*(j-2522) := by
  unfold stockIndex
  split_ifs <;> omega

def cut (j : ℕ) : ℕ := Rebate800Schedule.cutAt (stockIndex j)

def group (j : ℕ) : Group :=
  if j < 2522 then Rebate800Schedule.group j else Implicit.group Grid.Q terminalHigh (cut j) (cut (j+1))

noncomputable def block (j : ℕ) : Finset ℕ :=
  if j < 2522 then Rebate800Schedule.block j else Cutpoints.block (cut j) (cut (j+1))

noncomputable def priorAt (j : ℕ) : Finset ℕ := Rebate800Schedule.priorAt (stockIndex j)

def level (j : ℕ) : ℕ := Rebate800Schedule.level (stockIndex j)

def hitCap (j : ℕ) : ℕ := Rebate800Schedule.hitCap (stockIndex j)

theorem endpoint_cuts : cut seam = 8192 ∧ cut 2522 = 9680 ∧ cut count = 14928 := by decide

private theorem cut_gap {j : ℕ} (late : 2522 ≤ j) : cut (j+1) = cut j+32 := by
  unfold cut
  rw [index_big late, index_big (j:=j+1) (by omega)]
  unfold Rebate800Schedule.cutAt
  split_ifs <;> omega

private theorem group_certified (j : ℕ) : GroupCertificate Grid.Q terminalHigh (block j) (group j) 1 := by
  by_cases early : j < 2522
  · simpa only [group,block,ite_eq_left early] using Rebate800Schedule.certified j
  · rw [group,block,ite_eq_right early,ite_eq_right early]
    exact Implicit.certified verified_joint_mass_edge (by decide)
      (implicit_start (by unfold stockIndex; split_ifs <;> omega)) (by rw [cut_gap (by omega)]; omega)

private theorem prior_successor (j : ℕ) : priorAt j ∪ block j = priorAt (j+1) := by
  by_cases early : j < 2522
  · simpa only [priorAt,index_small early.le,index_small (Nat.succ_le_of_lt early),block,ite_eq_left early]
      using Rebate800Schedule.priorAt_union j
  · have late : 2522 ≤ j := by omega
    have big : ¬ stockIndex j < 1312 := by rw [index_big late]; omega
    have nextBig : ¬ stockIndex (j+1) < 1312 := by rw [index_big (by omega)]; omega
    simp only [priorAt,Rebate800Schedule.priorAt,ite_eq_right big,ite_eq_right nextBig,block,ite_eq_right early]
    apply NarrowReplay.implicit_prior_union
    · have start := implicit_start (j:=stockIndex j) (by omega)
      omega
    · change cut j ≤ cut (j+1)
      rw [cut_gap late]
      omega

private theorem prior_disjoint (j : ℕ) : Disjoint (priorAt j) (block j) := by
  by_cases early : j < 2522
  · simpa only [priorAt,index_small early.le,block,ite_eq_left early] using
      Rebate800Schedule.priorAt_disjoint j
  · have big : ¬ stockIndex j < 1312 := by rw [index_big (by omega)]; omega
    simp only [priorAt,Rebate800Schedule.priorAt,ite_eq_right big,block,ite_eq_right early]
    refine disjoint_left.mpr fun p earlier later => ?_
    have before := (Nat.mem_primesBelow.mp earlier).1
    have beyond := (mem_Ioc.mp (mem_filter.mp later).1).1
    change p < NarrowReplay.implicitCut (cut j)+1 at before
    change NarrowReplay.implicitCut (cut j) < p at beyond
    omega

private theorem group_level (j : ℕ) : (group j).score = level (j+1) := by
  by_cases early : j < 2522
  · simpa only [group,ite_eq_left early,level,index_small (Nat.succ_le_of_lt early)] using
      Rebate800Schedule.group_score j
  · have big : ¬ stockIndex (j+1) ≤ 1312 := by rw [index_big (by omega)]; omega
    have pos : stockIndex (j+1) ≠ 0 := by omega
    simp only [group,ite_eq_right early,level,Rebate800Schedule.level,ite_eq_right pos,ite_eq_right big]
    rfl

private theorem complete {j : ℕ} (used : (group j).size*(group j).score ≤ terminalHigh) :
    (block j).card = (group j).size := by
  by_cases bank : j < 1312
  · have early : j < 2522 := by omega
    simpa only [group,block,ite_eq_left early,Rebate800Schedule.group,ite_eq_left bank,bank_block bank]
      using bank_card bank
  · have raw : group j = Implicit.group Grid.Q terminalHigh (cut j) (cut (j+1)) := by
      by_cases early : j < 2522
      · simp only [group,ite_eq_left early,Rebate800Schedule.group,ite_eq_right bank,
          cut,index_small early.le,index_small (Nat.succ_le_of_lt early)]
      · simp only [group,ite_eq_right early]
    rw [raw] at used
    have positive := (group_certified j).score_pos
    rw [raw] at positive
    change 0 < Implicit.label (cut (j+1)) at positive
    exact False.elim ((Nat.lt_mul_div_succ terminalHigh positive).not_ge
      (by simpa [Implicit.group,Nat.mul_comm] using used))

private theorem hits_le {n A lo hi m j : ℕ}
    (band : InFiniteScore lo hi n) (scope : hi≤31296)
    (side : A=n^2 ∨ A=n*(n+1)) (member : m∈SieveMass.halfInterval n A) :
    (hits (block j) m).card ≤ hitCap j := by
  by_cases early : j < 2522
  · simpa only [block,ite_eq_left early,hitCap,index_small early.le] using
      Rebate800Schedule.hits_le (j:=j) band scope side member
  · have big : ¬ stockIndex j < 1312 := by rw [index_big (by omega)]; omega
    rw [hitCap,Rebate800Schedule.hitCap,ite_eq_right big,Rebate800Schedule.minScore,ite_eq_right big]
    have pos : 0 < Implicit.lowerLabel (Rebate800Schedule.cutAt (stockIndex j)) := by
      unfold Implicit.lowerLabel ImplicitBlock.pad Rebate800Schedule.cutAt
      split_ifs <;> omega
    refine hit_limit band scope side member pos (group_certified j).primes fun p inside => ?_
    exact Implicit.prime_from_lowerLabel verified_joint_mass_edge (implicit_start (by omega))
      (by simpa only [block,ite_eq_right early,cut] using inside)

private theorem cap_positive {j : ℕ} (within : j < count) : 0 < hitCap j := by
  have indexFit : stockIndex j ≤ stockIndex count := index_mono within.le
  have minFit : Rebate800Schedule.minScore (stockIndex j) ≤ 2*31296 := by
    have cutFit := Rebate800Schedule.cutAt_mono indexFit
    change cut j ≤ cut count at cutFit
    rw [endpoint_cuts.2.2] at cutFit
    unfold Rebate800Schedule.minScore Implicit.lowerLabel
    split_ifs <;> (change Rebate800Schedule.cutAt (stockIndex j) ≤ _ at cutFit) <;> omega
  have minPos : 0 < Rebate800Schedule.minScore (stockIndex j) := by
    unfold Rebate800Schedule.minScore Implicit.lowerLabel ImplicitBlock.pad Rebate800Schedule.cutAt
    split_ifs <;> omega
  have divPos := Nat.div_pos minFit minPos
  unfold hitCap Rebate800Schedule.hitCap
  split
  · exact lt_min divPos ((Rebate800Initial.ordinary_active (stockIndex j+1)).resolve_left (by omega))
  · exact divPos

noncomputable def plan : OrdinaryPlan where
  count := count
  group := group
  block := block
  priorAt := priorAt
  level := level
  hitCap := hitCap
  prior_zero := Rebate800Schedule.priorAt_zero
  prior_succ := prior_successor
  disjoint := prior_disjoint
  certified := group_certified
  complete := fun _ => complete
  score_succ := group_level
  level_zero := by decide
  min_level := by decide
  max_level := by decide
  level_mono := Rebate800Schedule.level_mono.comp index_mono
  hitCap_pos := cap_positive
  hits_le := fun _ => hits_le

/-- An existing physical stock state can start the continuation verbatim. -/
theorem state_iff_stock {n A lo j : ℕ} {words : TerminalWords} (within : j ≤ seam) :
    plan.State n A lo j words ↔ Rebate800Schedule.State n A lo j words := by
  have latest : Rebate800Schedule.recordedStage j = j :=
    Nat.findGreatest_eq (Rebate800Initial.ordinary_active j)
  have same : priorAt j = Rebate800Schedule.priorAt j := by
    unfold priorAt
    rw [index_small (by unfold seam Rebate800Schedule.count at within; omega)]
  have marked : plan.markedAt j = Rebate800Schedule.markedAt j := by
    simp only [OrdinaryPlan.markedAt,Rebate800Schedule.markedAt,plan,same]
    rfl
  have lvl : plan.level j = Rebate800Schedule.level j := by
    change level j = _
    unfold level
    rw [index_small (by unfold seam Rebate800Schedule.count at within; omega)]
  unfold OrdinaryPlan.State Rebate800Schedule.State
  rw [latest,marked,lvl]
  apply sound_congr_weight
  intro p mem
  obtain ⟨i,before,entered⟩ := Rebate800Schedule.enters_before (mem_sdiff.mp mem).1 (mem_sdiff.mp mem).2
  have early : i < seam := before.trans_le within
  have fit : i < 2522 := by unfold seam Rebate800Schedule.count at early; omega
  have member : p ∈ plan.block i := by simpa [plan,block,fit] using entered
  rw [plan.weight_on_block (by change i<count; unfold count seam Rebate800Schedule.count at *; omega) member,
    Rebate800Schedule.weight_on_block early entered]
  simp [plan,group,fit]

noncomputable def replayFromStock (initial : TerminalWords) : ℕ → TerminalWords
  | 0 => initial
  | i+1 =>
    let j := seam+i
    Rebate.advanceOrdinaryTwo 400 (replayFromStock initial i) Rebate800Initial.hard
      (decide (j=0)) Grid.Q (level j) (level j-800) (hitCap j) (group j)

/-- Replay only stages beyond the archived endpoint. Every prefix of that
continuation has a physical interpretation on the entire height band. -/
theorem replayFromStock_sound {n A lo hi steps : ℕ} {initial : TerminalWords}
    (large : 2^60≤n) (fits : lo≤33536) (band : InFiniteScore lo hi n) (scope : hi≤31296)
    (side : A=n^2 ∨ A=n*(n+1)) (within : seam+steps≤count)
    (anchor : Rebate800Schedule.State n A lo seam initial) :
    plan.State n A lo (seam+steps) (replayFromStock initial steps) := by
  induction steps with
  | zero => exact (state_iff_stock le_rfl).mpr anchor
  | succ i ih =>
    have step : seam+i<plan.count := by change seam+i<count; omega
    have prev := ih (by omega)
    rw [Nat.add_succ, replayFromStock]
    exact plan.step_sound step band scope side prev (base:=Rebate800Initial.hard)
      (fun c => (Rebate800Initial.base_bounds large fits band c).1)

#print axioms state_iff_stock
#print axioms replayFromStock_sound

end OppermannP2.HalfTerminalQuadratic.StockContinuation

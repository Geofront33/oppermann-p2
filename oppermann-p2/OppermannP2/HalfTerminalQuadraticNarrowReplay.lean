import OppermannP2.HalfTerminalQuadraticEvenFirstFees
import OppermannP2.HalfTerminalQuadraticBankFees

/-! A physical checkpoint can grow by any certified marked block. -/

namespace OppermannP2.HalfTerminalQuadratic.NarrowReplay

open Finset LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Greaves (GroupCertificate score)
open LegendreP2.Joint (hits)
open LegendreP2.MarkBuckets (bucket)
open SieveMass (halfInterval)
open HalfJoint (jointWeight localFee width)
open private narrow_large from OppermannP2.HalfTerminalQuadraticEvenFirstFees
open private lt_edge from LegendreP2.JointWindow
open private split_bucket from OppermannP2.HalfTerminalQuadraticBankFees

set_option maxRecDepth 35000
set_option maxHeartbeats 2400000

abbrev base : Finset ℕ := (5793:ℕ).primesBelow

noncomputable abbrev baseWords : Table := HardReplay.cachedPages.table

structure State where
  level : ℕ
  primes : Finset ℕ
  weights : ℕ → ℝ
  words : TerminalWords

structure State.Sound (n A : ℕ) (state : State) : Prop where
  physical : state.words.Sound Grid.Q n A 30812 state.level (decide (state.level=0))
    base state.primes state.weights
  weights : ∀ p∈state.primes,p.Prime ∧ score p < state.level ∧ score p-944 ≤ state.weights p ∧
    0 ≤ state.weights p ∧ state.weights p ≤ ((state.level-944:ℕ):ℝ)

noncomputable def start : State := ⟨0,∅,fun _=>0,TerminalWords.seed baseWords⟩

private theorem base_read {n A d s : ℕ} (band : InFiniteScore 30812 30813 n)
    (cell : TerminalCell 30812 base d s) : HalfJoint.hardMass Grid.Q n A d base ≤ baseWords.pos s ∧
      -HalfJoint.hardMass Grid.Q n A d base ≤ baseWords.neg s :=
  HardReplay.cached_hard HardReplay.pages_checked (narrow_large band) (by decide) band cell

theorem start_sound {n A : ℕ} (band : InFiniteScore 30812 30813 n) : start.Sound n A := by
  exact ⟨TerminalWords.seed_sound _ _ (fun cell=>base_read band cell),by simp [start]⟩

private theorem reweight {Q n A lower level : ℕ} {initial : Bool} {B P : Finset ℕ} {t : TerminalWords}
    {old new : ℕ → ℝ} (state : t.Sound Q n A lower level initial B P old)
    (agrees : ∀ p∈P,new p=old p) : t.Sound Q n A lower level initial B P new := by
  refine ⟨state.hard,?_⟩
  intro d s m cell chan live up
  have same : jointWeight n A B P new (channelResidual s m) =
      jointWeight n A B P old (channelResidual s m) := by
    funext x
    have sum : ∑ p∈hits P x,new p = ∑ p∈hits P x,old p := by
      apply sum_congr rfl
      intro p hp
      exact agrees p (filter_subset _ _ hp)
    simp only [jointWeight,LegendreP2.Joint.actual,LegendreP2.Joint.singleWeight,sum]
  rw [same]
  exact state.marked cell chan live up

noncomputable def State.advance (old : State) (B : Finset ℕ) (g : Group) (M : ℕ) : State :=
  ⟨g.score,old.primes∪B,fun p=>if p∈B then ((g.score-944:ℕ):ℝ) else old.weights p,
    old.words.advanceLocal baseWords (decide (old.level=0)) Grid.Q old.level (old.level-944) M g⟩

private theorem strictly_scored {p level : ℕ} (prime : p.Prime) (notTwo : p≠2)
    (scoreCap : p^128 ≤ 2^level) : score p < level := by
  have below : p^128 < 2^level := by
    refine lt_of_le_of_ne scoreCap ?_
    intro equal
    have divides : p ∣ p^128 := dvd_pow_self p (by decide)
    rw [equal] at divides
    exact notTwo ((Nat.dvd_prime Nat.prime_two).mp (prime.dvd_of_dvd_pow divides) |>.resolve_left prime.ne_one)
  have hp : (p:ℝ) < Cutpoints.edge (level:ℕ) := by
    have need : smallScore p < level := by
      apply (Nat.log2_lt (pow_ne_zero 128 prime.ne_zero)).2
      exact below
    exact (BuchstabTwoCut.score_lt_edge prime).mp need
  exact (lt_edge prime _).mpr hp

theorem State.advance_sound {n A M : ℕ} {B : Finset ℕ} {g : Group} {old : State}
    (band : InFiniteScore 30812 30813 n) (valid : old.Sound n A)
    (cert : GroupCertificate Grid.Q terminalHigh B g 1) (ordered : old.level ≤ g.score)
    (large : 944 ≤ g.score) (positive : 0 < M)
    (disjoint : Disjoint (base∪old.primes) B)
    (complete : g.size*g.score ≤ terminalHigh → B.card=g.size)
    (count : ∀ x∈halfInterval n A,(hits B x).card ≤ M) : (old.advance B g M).Sound n A := by
  let next := old.advance B g M
  have separated {p : ℕ} (pOld : p∈old.primes) : p∉B :=
    disjoint_left.mp disjoint (mem_union_right _ pOld)
  have oldMark (p : ℕ) (hp : p∈old.primes) : next.weights p=old.weights p :=
    ite_eq_right (separated hp)
  have fresh (p : ℕ) (hp : p∈B) : next.weights p=((g.score-944:ℕ):ℝ) := ite_eq_left hp
  have primes : ∀ p∈base∪old.primes,p.Prime := by
    intro p hp
    rcases mem_union.mp hp with earlier | marked
    · exact (Nat.mem_primesBelow.mp earlier).2
    · exact (valid.weights p marked).1
  have starts : decide (old.level=0)=true ∨ 0<old.level := by
    by_cases start : old.level=0
    · simp [start]
    · exact Or.inr (Nat.pos_of_ne_zero start)
  have pastBounds : ∀ p∈old.primes,0 ≤ next.weights p ∧ next.weights p ≤ ((old.level-944:ℕ):ℝ) := by
    intro p hp
    rw [oldMark p hp]
    exact (valid.weights p hp).2.2.2
  have continued := TerminalWords.advance_sound (reweight valid.physical oldMark) cert (by decide)
    positive disjoint primes ordered starts large complete pastBounds (Nat.sub_le_sub_right ordered 944)
    fresh count baseWords (fun cell=>(base_read band cell).1)
  have nonzero : decide (g.score=0)=false := decide_eq_false (by omega)
  constructor
  · change next.words.Sound Grid.Q n A 30812 g.score (decide (g.score=0)) base (old.primes∪B) next.weights
    rw [nonzero]
    exact TerminalWords.advanceLocal_sound continued
  · intro p hp
    rcases mem_union.mp hp with earlier | current
    · have oldValues := valid.weights p earlier
      change p.Prime ∧ score p < g.score ∧ score p-944 ≤ next.weights p ∧
        0 ≤ next.weights p ∧ next.weights p ≤ ((g.score-944:ℕ):ℝ)
      rw [oldMark p earlier]
      exact ⟨oldValues.1,oldValues.2.1.trans_le (Nat.cast_le.mpr ordered),oldValues.2.2.1,
        oldValues.2.2.2.1,oldValues.2.2.2.2.trans (Nat.cast_le.mpr (Nat.sub_le_sub_right ordered 944))⟩
    · have prime := cert.primes p current
      have notTwo : p≠2 := by
        rintro rfl
        have baseTwo : 2∈base := Nat.mem_primesBelow.mpr ⟨by decide,Nat.prime_two⟩
        exact disjoint_left.mp disjoint (mem_union_left _ baseTwo) current
      have below := strictly_scored prime notTwo (by simpa using cert.scored p current)
      change p.Prime ∧ score p < g.score ∧ score p-944 ≤ next.weights p ∧
        0 ≤ next.weights p ∧ next.weights p ≤ ((g.score-944:ℕ):ℝ)
      rw [fresh p current,Nat.cast_sub large]
      exact ⟨prime,below,sub_le_sub_right below.le _,sub_nonneg.mpr (Nat.cast_le.mpr large),le_rfl⟩

theorem State.bank_advance_sound {n A a b : ℕ} {g : Group} {old : State}
    (band : InFiniteScore 30812 30813 n) (valid : old.Sound n A)
    (earlier : old.primes=bucket 1600 a) (early : 1600 ≤ a)
    (ordered : old.level ≤ g.score) (label : g.score=b) (range : a ≤ b)
    (cert : GroupCertificate Grid.Q terminalHigh (bucket a b) g 1)
    (size : (bucket a b).card=g.size) (nonempty : 0<g.size) :
    (old.advance (bucket a b) g g.size).Sound n A := by
  have disjoint : Disjoint (base∪old.primes) (bucket a b) := by
    rw [earlier,show base=(5793:ℕ).primesBelow from rfl,←HardReplay.cutoff_eq,Greaves.First.prior_union early]
    exact Greaves.First.bucket_disjoint.symm
  exact State.advance_sound band valid cert ordered (by rw [label]; omega) nonempty disjoint
    (fun _=>size) (fun _ _=>(card_le_card (filter_subset _ _)).trans_eq size)

theorem State.bank_advance_primes {a b M : ℕ} {g : Group} {old : State}
    (earlier : old.primes=bucket 1600 a) (early : 1600 ≤ a) (range : a ≤ b) :
    (old.advance (bucket a b) g M).primes=bucket 1600 b := by
  change old.primes∪bucket a b=bucket 1600 b
  rw [earlier,←split_bucket early range]

noncomputable def State.selectWords (expected : State) (stored : TerminalWords) (select : ℕ→Prop)
    [DecidablePred select] : State :=
  {expected with words:=selectedFill baseWords stored select (expected.level-944)}

theorem State.selectWords_sound {n A : ℕ} {expected : State} {stored : TerminalWords} {select : ℕ→Prop}
    [DecidablePred select] (band : InFiniteScore 30812 30813 n) (valid : expected.Sound n A)
    (check : ∀ s ≤ terminalHigh,select s → CoversAt expected.words stored (decide (expected.level=0)) expected.level s) :
    (expected.selectWords stored select).Sound n A :=
  ⟨valid.physical.transfer_selected check (fun p hp=>(valid.weights p hp).2.2.2)
    (fun cell=>(base_read band cell).1),valid.weights⟩

theorem State.price_sound {n A p : ℕ} {s : State} (phys : s.Sound n A) (prime : p.Prime)
    (start : 1600 ≤ s.level) (room : 2*s.level+30341 ≤ 61626) (lower : s.level ≤ smallScore p)
    (upper : smallScore p < 30341) :
    (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n A p 5793 (61626:ℕ) (30341:ℕ)/(30341:ℕ) ≤
      roundedOffer s.words 30812 30813 (smallScore p) (EvenSeed.evenOffset 30812 (smallScore p)) := by
  have nz : decide (s.level=0)=false := decide_eq_false (by omega)
  apply EvenPilot.narrowPrice_sound prime start lower upper room
  · intro q hq
    exact ⟨(phys.weights q hq).1,(phys.weights q hq).2.1,(phys.weights q hq).2.2.1⟩
  · simpa only [nz] using phys.physical

#print axioms State.advance_sound
#print axioms State.selectWords_sound
#print axioms State.price_sound

end OppermannP2.HalfTerminalQuadratic.NarrowReplay

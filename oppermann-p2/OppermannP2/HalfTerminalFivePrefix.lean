import OppermannP2.HalfTerminalFiveAdvance
import LegendreP2.JointWindow
import LegendreP2.BuchstabTwoCutPhysical

/-! Grow a terminal prime prefix while assigning each group its upper score. -/

namespace OppermannP2.HalfTerminalFive

set_option maxRecDepth 6000

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Greaves (GroupCertificate score)
open LegendreP2.Joint (hits)
open HalfTerminalQuadratic (TerminalCell terminalHigh)
open private lt_edge from LegendreP2.JointWindow

abbrev basePrimes : Finset ℕ := (8192:ℕ).primesBelow

structure Prefix where
  level : ℕ
  primes : Finset ℕ
  weight : ℕ → ℝ
  state : State

structure Prefix.Sound (n A lo : ℕ) (current : Prefix) : Prop where
  physical : current.state.Sound n A lo basePrimes current.primes current.weight current.level
  origin : current.level=0 → current.primes=∅
  prices : ∀ p ∈ current.primes,p.Prime ∧ score p < current.level ∧
    score p-832 ≤ current.weight p ∧ 0 ≤ current.weight p ∧
    current.weight p ≤ ((current.level-832:ℕ):ℝ)

def Prefix.seed (base : Table) : Prefix := ⟨0,∅,fun _ => 0,State.seed base⟩

theorem Prefix.seed_sound {n A lo : ℕ} {base : Table}
    (known : ∀ {d s}, TerminalCell lo basePrimes d s →
      hardMass Grid.Q n A d basePrimes ≤ base.pos s ∧ -hardMass Grid.Q n A d basePrimes ≤ base.neg s) :
    (Prefix.seed base).Sound n A lo := by
  exact ⟨State.seed_sound _ known,fun _ => rfl,by simp [Prefix.seed]⟩

private theorem equal_weights {n A lo level : ℕ} {B P : Finset ℕ} {state : State}
    {old new : ℕ → ℝ} (valid : state.Sound n A lo B P old level) (agrees : ∀ p ∈ P,new p=old p) :
    state.Sound n A lo B P new level := by
  have same (r : ℝ) : jointWeight n A B P new r = jointWeight n A B P old r := by
    funext x
    have sum : ∑ p ∈ hits P x,new p = ∑ p ∈ hits P x,old p := by
      apply sum_congr rfl
      intro p hp
      exact agrees p (filter_subset _ _ hp)
    simp only [jointWeight,LegendreP2.Joint.actual,LegendreP2.Joint.singleWeight,sum]
  constructor
  · exact valid.hard
  · intro d s cell live up
    rw [same]
    exact valid.center cell live up
  · intro d s cell live
    rw [same]
    exact valid.rightNeg cell live

private theorem prime_score_lt {p u : ℕ} (prime : p.Prime) (notTwo : p≠2)
    (bound : p^128 ≤ 2^u) : score p < u := by
  have below : p^128 < 2^u := by
    apply lt_of_le_of_ne bound
    intro equal
    have divides := dvd_pow_self p (by decide : 128≠0)
    rw [equal] at divides
    exact notTwo ((Nat.dvd_prime Nat.prime_two).mp
      (prime.dvd_of_dvd_pow divides) |>.resolve_left prime.ne_one)
  exact (lt_edge prime _).mpr ((BuchstabTwoCut.score_lt_edge prime).mp
    ((Nat.log2_lt (pow_ne_zero 128 prime.ne_zero)).mpr below))

noncomputable def Prefix.advance (old : Prefix) (base : Table) (B : Finset ℕ) (g : Group) : Prefix :=
  ⟨g.score,old.primes∪B,
    fun p => if p∈B then (g.score:ℝ)-832 else old.weight p,
    old.state.advance base (decide (old.level=0)) ((old.level-832:ℕ):ℤ) g⟩

theorem Prefix.advance_sound {n A lo : ℕ} {base : Table} {old : Prefix} {B : Finset ℕ} {g : Group}
    (valid : old.Sound n A lo) (ordered : old.level ≤ g.score) (rebate : 832 ≤ g.score)
    (disjoint : Disjoint (basePrimes∪old.primes) B)
    (known : ∀ {d s}, TerminalCell lo basePrimes d s → hardMass Grid.Q n A d basePrimes ≤ base.pos s)
    (cert : GroupCertificate Grid.Q terminalHigh B g 1) :
    (old.advance base B g).Sound n A lo := by
  let next := old.advance base B g
  have oldValues (p : ℕ) (hp : p ∈ old.primes) : next.weight p=old.weight p :=
    ite_eq_right (disjoint_left.mp disjoint (mem_union_right _ hp))
  have newValues (p : ℕ) (hp : p ∈ B) : next.weight p=(g.score:ℝ)-832 := ite_eq_left hp
  have primes (p : ℕ) (hp : p ∈ basePrimes∪old.primes) : p.Prime := by
    rcases mem_union.mp hp with small|marked
    · exact (Nat.mem_primesBelow.mp small).2
    · exact (valid.prices p marked).1
  have start : decide (old.level=0)=true → old.primes=∅ := fun hyp => valid.origin (of_decide_eq_true hyp)
  have oldPrice (p : ℕ) (hp : p ∈ old.primes) :
      0 ≤ next.weight p ∧ next.weight p ≤ (((old.level-832:ℕ):ℤ):ℝ) := by
    rw [oldValues p hp,Int.cast_natCast]
    exact (valid.prices p hp).2.2.2
  have nextPrice : ((old.level-832:ℕ):ℤ) ≤ (g.score:ℤ)-832 := by omega
  constructor
  · exact State.advance_sound (equal_weights valid.physical oldValues) _ start (Int.natCast_nonneg _)
      oldPrice nextPrice known primes disjoint ordered rebate newValues cert
  · exact fun h => False.elim (by change g.score=0 at h; omega)
  · intro p hp
    change p ∈ old.primes∪B at hp
    change p.Prime ∧ score p < g.score ∧ score p-832 ≤ next.weight p ∧ 0 ≤ next.weight p ∧
      next.weight p ≤ ((g.score-832:ℕ):ℝ)
    rcases mem_union.mp hp with earlier|added
    · rw [oldValues p earlier]
      obtain ⟨prime,below,charge,nonneg,cap⟩ := valid.prices p earlier
      have larger := Nat.cast_le (α:=ℝ).mpr (Nat.sub_le_sub_right ordered 832)
      exact ⟨prime,below.trans_le (by exact_mod_cast ordered),charge,nonneg,cap.trans larger⟩
    · have prime := cert.primes p added
      have notTwo : p≠2 := by
        intro same
        subst p
        have firstPrime : 2 ∈ basePrimes := Nat.mem_primesBelow.mpr ⟨by decide,Nat.prime_two⟩
        exact disjoint_left.mp disjoint (mem_union_left _ firstPrime) added
      have strict := prime_score_lt prime notTwo (cert.scored p added)
      rw [newValues p added,Nat.cast_sub rebate]
      exact ⟨prime,strict,sub_le_sub_right strict.le _,sub_nonneg.mpr (by exact_mod_cast rebate),le_rfl⟩

#print axioms Prefix.seed_sound
#print axioms Prefix.advance_sound

end OppermannP2.HalfTerminalFive

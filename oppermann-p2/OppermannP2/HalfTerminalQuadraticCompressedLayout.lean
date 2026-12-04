import OppermannP2.HalfTerminalQuadraticImplicit
import OppermannP2.HalfTerminalQuadraticExactReplay

/-! The actual 2048 implicit blocks in the compressed terminal certificate. -/

namespace OppermannP2.HalfTerminalQuadratic.Compressed

open Finset LegendreP2 LegendreP2.FiniteSieve Cutpoints
open HalfJoint.ImplicitGroups (MassEdgeBound)
open ExactReplay (physicalHigh)
open LegendreP2.Joint (hits)
open SieveMass (halfInterval)

def nominal (i : ℕ) : ℕ := if i≤1600 then 3200+2*i else 6400+4*(i-1600)

noncomputable def previousCut (i : ℕ) : ℕ := cut (2^25) (target (nominal i))

noncomputable def previousPrimes (i : ℕ) : Finset ℕ := (previousCut i+1).primesBelow

noncomputable def block (i : ℕ) : Finset ℕ := Cutpoints.block (nominal i) (nominal (i+1))

def group (i : ℕ) : Group := Implicit.group Grid.Q terminalHigh (nominal i) (nominal (i+1))

def occupancy (i : ℕ) : ℕ := (2*physicalHigh)/Implicit.lowerLabel (nominal i)

private theorem width (i : ℕ) : nominal i+2 ≤ nominal (i+1) := by
  unfold nominal; split_ifs <;> omega

theorem last_label : (group 2047).score=8193 := by decide +kernel

theorem block_certificate (bound : MassEdgeBound) (i : ℕ) :
    Greaves.GroupCertificate Grid.Q terminalHigh (block i) (group i) 1 := by
  apply Implicit.certified bound (by decide) _ (width i)
  unfold nominal
  split_ifs <;> omega

theorem hit_bound (bound : MassEdgeBound) {n A lo hi m i : ℕ}
    (row : InFiniteScore lo hi n) (scope : hi≤physicalHigh)
    (side : A=n^2 ∨ A=n*(n+1)) (member : m∈halfInterval n A) :
    (hits (block i) m).card ≤ occupancy i := by
  have positive : 0<Implicit.lowerLabel (nominal i) := by
    unfold Implicit.lowerLabel nominal LegendreP2.ImplicitBlock.pad
    split_ifs <;> omega
  have minimum : ∀ p∈block i,2^Implicit.lowerLabel (nominal i) ≤ p^128 := by
    intro p hp
    apply Implicit.prime_from_lowerLabel bound _ hp
    unfold nominal; split_ifs <;> omega
  exact hit_limit row scope side member positive (block_certificate bound i).primes minimum

private theorem cut_monotone (i : ℕ) : previousCut i≤previousCut (i+1) := by
  have positive : (0:ℝ)<nominal i := by
    unfold nominal; split_ifs <;> exact_mod_cast (by omega : 0< _)
  unfold previousCut target
  apply cut_mono _
  apply Real.log_le_log (by positivity)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (Nat.le_trans (Nat.le_add_right _ _) (width i))

theorem prior_union (i : ℕ) : previousPrimes i∪block i=previousPrimes (i+1) := by
  ext p
  simp only [previousPrimes,mem_union,Nat.mem_primesBelow,block,Cutpoints.block,mem_filter,mem_Ioc]
  change (p<previousCut i+1 ∧ p.Prime) ∨ (previousCut i<p ∧ p≤previousCut (i+1)) ∧ p.Prime ↔
    p<previousCut (i+1)+1 ∧ p.Prime
  have increasing := cut_monotone i
  constructor
  · rintro (⟨small,pr⟩|⟨⟨_,upper⟩,pr⟩) <;> exact ⟨by omega,pr⟩
  · rintro ⟨upper,pr⟩
    by_cases before : p≤previousCut i
    · exact Or.inl ⟨by omega,pr⟩
    · exact Or.inr ⟨⟨by omega,by omega⟩,pr⟩

theorem prior_disjoint (i : ℕ) : Disjoint (previousPrimes i) (block i) := by
  apply disjoint_left.mpr
  intro p earlier fresh
  have left := (mem_Ioc.mp (mem_filter.mp fresh).1).1
  have old := (Nat.mem_primesBelow.mp earlier).1
  change p < previousCut i+1 at old
  change previousCut i < p at left
  omega

theorem prior_first : previousPrimes 0 = Greaves.First.prior 3200 := by
  have atStart : previousCut 0=2^25 := by norm_num [previousCut,nominal,target]
  have first : edge (3200:ℕ) = ((2^25:ℕ):ℝ) := by
    norm_num [edge,show ((3200:ℕ):ℝ)/128=(25:ℕ) by norm_num,Real.rpow_natCast]
  unfold previousPrimes Greaves.First.prior
  rw [atStart,first,Nat.ceil_natCast]
  ext p
  simp only [Nat.mem_primesBelow]
  constructor
  · rintro ⟨bound,prime⟩
    refine ⟨lt_of_le_of_ne (by omega) ?_,prime⟩
    intro eq
    exact Nat.Prime.not_prime_pow (by decide : 2≤25) (eq ▸ prime)
  · exact fun ⟨bound,prime⟩=>⟨bound.trans (Nat.lt_succ_self _),prime⟩

#print axioms last_label
#print axioms block_certificate
#print axioms hit_bound
#print axioms prior_first

end OppermannP2.HalfTerminalQuadratic.Compressed

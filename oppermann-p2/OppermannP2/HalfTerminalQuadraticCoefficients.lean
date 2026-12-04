import OppermannP2.HalfTerminalQuadraticLattice

/-! Compare the finite cached group coefficients to their proved source group. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2 LegendreP2.FiniteSieve
open Greaves (GroupCertificate)

def freezeGroup (score size : ℕ) (low high : Array ℕ) : Group :=
  ⟨score,size,fun j=>low[j]?.getD 0,fun j=>high[j]?.getD 0⟩

def checkGroup (top : ℕ) (source frozen : Group) : Bool :=
  decide (source.score=frozen.score ∧ source.size=frozen.size) &&
  (List.range (top/source.score+1)).all (fun j=>
    if j ≤ source.size then decide (source.low j=frozen.low j ∧ source.high j=frozen.high j)
    else decide (frozen.low j=0))

theorem freezeGroup_cert {Q top : ℕ} {B : Finset ℕ} {source frozen : Group}
    (expected : GroupCertificate Q top B source 1) (cached : checkGroup top source frozen=true) :
    GroupCertificate Q top B frozen 1 := by
  obtain ⟨header,words⟩ := Bool.and_eq_true_iff.mp cached
  obtain ⟨score,size⟩ : source.score=frozen.score ∧ source.size=frozen.size := of_decide_eq_true header
  refine ⟨score ▸ expected.score_pos,?_,expected.primes,?_,?_⟩
  · intro fits
    rw [←size]
    exact expected.full (by rwa [score,size])
  · intro p hp
    rw [←score]
    exact expected.scored p hp
  · intro j fits
    have proofFits : j*source.score≤top := by rwa [score]
    have ready : j ≤ top/source.score := (Nat.le_div_iff_mul_le expected.score_pos).mpr proofFits
    have word := List.all_eq_true.mp words j (List.mem_range.mpr (by omega))
    by_cases actual : j ≤ source.size
    · obtain ⟨p,m⟩ : source.low j=frozen.low j ∧ source.high j=frozen.high j :=
        of_decide_eq_true (by simpa only [ite_eq_left actual] using word)
      rw [←p,←m]
      exact expected.enclosure j proofFits
    · have incomplete : B.card ≤ source.size :=
        expected.full ((Nat.mul_le_mul_right _ (by omega : source.size ≤ j)).trans proofFits)
      have empty : B.powersetCard j=∅ := Finset.powersetCard_eq_empty.mpr (by omega)
      have zero : frozen.low j=0 := of_decide_eq_true (by simpa only [ite_eq_right actual] using word)
      simp only [BlockSieve.coeff,empty,sum_empty,zero,Nat.cast_zero,mul_zero]
      exact ⟨le_rfl,Nat.cast_nonneg _⟩

#print axioms freezeGroup_cert

end OppermannP2.HalfTerminalQuadratic

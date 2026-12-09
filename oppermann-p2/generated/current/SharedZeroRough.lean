import SharedZeroReadout
import ExtendedSeedTransport

/-! The 552 row starts all read one of two adjacent words of the old
ordinary lower table, including the word repeated in the new left strip. -/

namespace OppermannP2.FiniteFeeChord.Zero800

open Finset LegendreP2 FiniteSieve SimdWords
open HalfJoint HalfTerminalQuadratic.Rebased
open HalfGreaves.Recurrence (multiples hardWeight)
open SievePointwise (halfSupport)
open private rough_support from OppermannP2.HalfJointFee

noncomputable section

def rowRoot (j : ℕ) : ℕ := reference-(rowLo j-1)

theorem rowRoot_read (j : ℕ) : rowRoot j-17664 = if j=0 then 1 else 0 := by
  simp only [rowRoot,rowLo,reference]
  split <;> omega

theorem rough_of_seed_words {n A j lowerBound : ℕ} {old : Packed.Pair}
    (zero : lowerBound ≤ digit old.b 0) (one : lowerBound ≤ digit old.b 1)
    (sound : OrdinarySound Grid.Q n A reference (rowLo j-1) base
      (Simd.wordTable Simd.words (liftPacked 17664 old))) :
    (lowerBound:ℝ) ≤ (Grid.Q:ℝ)/HalfJoint.width n *
      ∑ m ∈ halfSupport n A ((2:ℝ)^14),HalfGreaves.peakWeight n A m := by
  have valid : Cell reference (rowLo j-1) base 1 (rowRoot j) := by
    refine ⟨by decide,by unfold rowRoot; omega,le_rfl,?_ ,?_⟩
    · simp [rowRoot]
    · intro p _
      simp
  have physical := (sound valid).2
  rw [liftPacked_table,base_eq] at physical
  simp only [liftTable,Simd.wordTable,Simd.words,Int.cast_neg,Int.cast_natCast] at physical
  have word : lowerBound ≤ digit old.b (rowRoot j-17664) := by
    rw [rowRoot_read]
    split <;> assumption
  have bound : (lowerBound:ℝ) ≤ hardMass Grid.Q n A 1 (2^14:ℕ).primesBelow :=
    (by exact_mod_cast word : (lowerBound:ℝ) ≤ _).trans (neg_le_neg_iff.mp physical)
  have convert : hardMass Grid.Q n A 1 (2^14:ℕ).primesBelow =
      (Grid.Q:ℝ)/HalfJoint.width n*∑ m ∈ halfSupport n A ((2:ℝ)^14), HalfGreaves.peakWeight n A m := by
    rw [show (2:ℝ)^14 = (((2:ℕ)^14:ℕ):ℝ) by norm_num,rough_support,sum_filter]
    simp [hardMass,signed,sign,multiples,hardWeight,div_eq_mul_inv]
  exact bound.trans_eq convert

#print axioms rough_of_seed_words

end
end OppermannP2.FiniteFeeChord.Zero800

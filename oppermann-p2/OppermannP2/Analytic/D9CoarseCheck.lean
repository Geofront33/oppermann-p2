import OppermannP2.Analytic.D9CoarseMarked

/-! Check the rectangle choices after the direct low-modulus prefix. -/

namespace OppermannP2.D9CoarseProfile

open Finset D9Terminal

structure Row where
  skip : ℕ
  tail : Array Method

def Row.method (entry : Row) (r : ℕ) : Method :=
  if r < entry.skip then .early else entry.tail[r-entry.skip]?.getD .early

def Row.check (entry : Row) (i j a : ℕ) : Prop :=
  9 ≤ j ∧ entry.skip+entry.tail.size=lastBit j+1 ∧
    (entry.skip=0 ∨ Method.early.valid i (entry.skip-1) a) ∧
    ∀ k : Fin entry.tail.size, (entry.tail[k]).valid i (entry.skip+k.val) a

instance (entry : Row) (i j a : ℕ) : Decidable (entry.check i j a) := by
  unfold Row.check
  infer_instance

theorem Row.checked {entry : Row} {i j a : ℕ} (valid : entry.check i j a) :
    9 ≤ j ∧ ∀ r ∈ Icc 0 (lastBit j), (entry.method r).valid i r a := by
  obtain ⟨level, length, early, tail⟩ := valid
  refine ⟨level, ?_⟩
  intro r hr
  unfold Row.method
  split_ifs with low
  · rcases early with zero | fits
    · omega
    · unfold Method.valid at fits ⊢
      omega
  · have where_ : r-entry.skip < entry.tail.size := by have h := (mem_Icc.mp hr).2; omega
    rw [Array.getElem?_eq_getElem where_, Option.getD_some]
    have hit := tail ⟨r-entry.skip,where_⟩
    simpa only [Fin.getElem_fin, Nat.add_sub_of_le (le_of_not_gt low)] using hit

#print axioms Row.checked

end OppermannP2.D9CoarseProfile

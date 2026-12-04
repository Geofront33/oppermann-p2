import OppermannP2.Analytic.AdaptivePairProfileTables
import OppermannP2.Analytic.AdaptivePairSpatialData

/-! Read the selected support mode in each terminal bin, and transfer
each exact word to the count of actual moduli. -/

namespace OppermannP2.AdaptivePairSupportReadout

open Finset Real
open AdaptivePairCandidates (Candidate entry)
open AdaptivePairProfileTables (ordinary strong half)
open AdaptivePairOrders (orders width)
open AdaptivePairSpatialData (atBin)
open HalfTable.Packed (read)
open BrunBudget (value fractionWord)

noncomputable def readout (c : Candidate) (k : ℕ) : ℕ → Option ℕ
  | 0 => if h : 1 ≤ k ∧ k ≤ 15 then
      some (read ((ordinary c.penalty16 ⟨k-1,by omega⟩).read c.p) false c.level)
    else none
  | 1 => if c.penalty16 = true ∧ k = 3 then
      some (read (half.read c.p) false c.level <<< 6)
    else none
  | 2 => if h : 1 ≤ k ∧ k ≤ 2 then
      some (read ((strong c.penalty16 ⟨k-1,by omega⟩).read c.p) false c.level <<< (4*k))
    else none
  | 3 => some (fractionWord 623 1000)
  | _+4 => none

noncomputable def checked (i k : ℕ) : Prop :=
  readout (entry i) k (atBin i k).1 = some (atBin i k).2

noncomputable instance (i k : ℕ) : Decidable (checked i k) := by
  unfold checked
  infer_instance

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem first_row : ∀ k : Fin 15, checked 0 (k.val+1) := by
  decide +kernel

end OppermannP2.AdaptivePairSupportReadout

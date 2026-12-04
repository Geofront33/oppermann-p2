import OppermannP2.HalfTableFirstD9PairRows
import OppermannP2.FineD9PairLocal

/-! Refund readout of the cropped physical pair boxes in the first D9 cell. -/

namespace OppermannP2.FirstD9PhysicalRefund

open Finset FineD9
open HalfTable.Packed.FirstD9Pairs (table)

noncomputable def boxWord (p q : ℕ) : ℕ :=
  max (quarterBitWord 3945 0 190 1957 955 252 (p,q) table)
    (localFineWord 3945 0 190 1957 955 252 (p,q) table)

noncomputable def rowChunk (p lo hi : ℕ) : ℕ := ∑ q ∈ Ico lo hi, boxWord p q

noncomputable def word : ℕ := ∑ p ∈ Ico 47 63, rowChunk p 47 108

theorem join_row {p lo mid hi a b : ℕ} (left : rowChunk p lo mid = a) (right : rowChunk p mid hi = b)
    (lm : lo ≤ mid) (mh : mid ≤ hi) : rowChunk p lo hi = a+b := by
  unfold rowChunk at *
  rw [← left, ← right, sum_Ico_consecutive _ lm mh]

end OppermannP2.FirstD9PhysicalRefund

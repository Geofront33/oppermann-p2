import Mathlib

/-! Adjacent integer receipts have one generic concatenation proof. -/

namespace OppermannP2.FiniteIntervalReceipts

def totalCount {α : Type*} (rows : List (ℕ × α)) : ℕ :=
  (rows.map Prod.fst).sum

def totalAmount {α : Type*} [AddMonoid α] (rows : List (ℕ × α)) : α :=
  (rows.map Prod.snd).sum

inductive Pieces {α : Type*} (part : ℕ → ℕ → α) : ℕ → List (ℕ × α) → Prop
  | nil (start : ℕ) : Pieces part start []
  | cons {start count : ℕ} {a : α} {rest : List (ℕ × α)}
      (first : part start count=a) (later : Pieces part (start+count) rest) :
      Pieces part start ((count,a)::rest)

theorem Pieces.total {α : Type*} [AddMonoid α] {part : ℕ → ℕ → α}
    (empty : ∀ start, part start 0=0)
    (split : ∀ start first rest, part start (first+rest)=part start first+part (start+first) rest)
    {start : ℕ} {rows : List (ℕ × α)} (checked : Pieces part start rows) :
    part start (totalCount rows)=totalAmount rows := by
  induction checked with
  | nil start => exact empty start
  | @cons start count a rest first later tail =>
    change part start (count+totalCount rest)=a+totalAmount rest
    exact (split start count (totalCount rest)).trans (congrArg₂ (·+·) first tail)

inductive Ranges (P : ℕ → Prop) : ℕ → List ℕ → Prop
  | nil (start : ℕ) : Ranges P start []
  | cons {start count : ℕ} {rest : List ℕ}
      (first : ∀ i : Fin count, P (start+i.val)) (later : Ranges P (start+count) rest) :
      Ranges P start (count::rest)

theorem Ranges.atIndex {P : ℕ → Prop} {start : ℕ} {lengths : List ℕ}
    (checked : Ranges P start lengths) {i : ℕ} (lo : start ≤ i) (hi : i < start+lengths.sum) : P i := by
  induction checked with
  | nil start => simp only [List.sum_nil,Nat.add_zero] at hi; omega
  | @cons start count rest first later tail =>
    by_cases here : i < start+count
    · have index : i-start < count := by omega
      simpa only [Nat.add_sub_of_le lo] using first ⟨i-start,index⟩
    · exact tail (le_of_not_gt here) (by simpa only [List.sum_cons,Nat.add_assoc] using hi)

#print axioms Pieces.total
#print axioms Ranges.atIndex

end OppermannP2.FiniteIntervalReceipts

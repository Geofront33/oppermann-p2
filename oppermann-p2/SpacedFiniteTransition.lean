import AuditSpacedSixCountBudget
import SpacedReceipts

namespace SpacedSixBudgets

open OppermannP2 HalfTerminalQuadratic Shared HalfJoint HalfTerminalFive
open LegendreP2 FiniteSieve
open PromotedCutoff.SpacedReceipts

set_option exponentiation.threshold 45000

def ReceiptCover (last : ℕ) (keep : ℕ → Prop) (frames : ℕ → TerminalWords) : Prop :=
  ∀ b ∈ budgets, ∃ fee, Receipt 6 last keep frames b fee

theorem scaled_at {n last : ℕ} {b : Budget} {keep : ℕ → Prop} {frames : ℕ → TerminalWords}
    (states : StateFamily frames last keep) (readouts : ReceiptCover last keep frames)
    (member : b ∈ budgets) (ready : Restart.ready b) (band : InFiniteScore b.lo b.hi n) :
    ScaledTentCountAt (reserve b) (b.hi-400) (b.hi-1200) n := by
  obtain ⟨_, receipt⟩ := readouts b member
  exact receipt.scaled (by decide) states ready band (Nat.add_sub_of_le ready.2.2.2.2.le).le

theorem counts_of_receipts {n last : ℕ} {keep : ℕ → Prop} {frames : ℕ → TerminalWords}
    (states : StateFamily frames last keep) (readouts : ReceiptCover last keep frames)
    (band : InFiniteScore 4992 31296 n) : TentCountAt 3421467 n :=
  counts_of_rows band (fun _ member ready inside => scaled_at states readouts member ready inside)

/-- The finite-height interval is the natural-number form of
`78 ≤ log₂ (n² + 2*n) < 489`. -/
theorem counts_at_height {n last : ℕ} {keep : ℕ → Prop} {frames : ℕ → TerminalWords}
    (states : StateFamily frames last keep) (readouts : ReceiptCover last keep frames)
    (lower : 2^78 ≤ n^2+2*n) (upper : n^2+2*n < 2^489) : TentCountAt 3421467 n := by
  have square : (n+1)^2 = n^2+2*n+1 := by ring
  have lo : 2^78 ≤ (n+1)^2 := by rw [square]; omega
  have hi : (n+1)^2 ≤ 2^489 := by rw [square]; omega
  have left := Nat.pow_le_pow_left lo 64
  have right := Nat.pow_le_pow_left hi 64
  rw [←pow_mul, ←pow_mul] at left right
  exact counts_of_receipts states readouts ⟨left, right⟩

theorem holds_of_count {n divisor : ℕ} (start : 2 ≤ n)
    (count : TentCountAt divisor n) : HoldsAt n := by
  classical
  have radiusPositive : 0 < 2*halfRadius n := by unfold halfRadius; omega
  have onSide {a b : ℕ} (lower : 2*halfRadius n ≤ divisor*((Finset.Ioo a b).filter IsP2).card) :
      ∃ m : ℕ, a < m ∧ m < b ∧ IsP2 m := by
    have nonempty : 0 < ((Finset.Ioo a b).filter IsP2).card := by
      apply Nat.pos_of_ne_zero
      intro empty
      rw [empty, Nat.mul_zero] at lower
      omega
    obtain ⟨m, member⟩ := Finset.card_pos.mp nonempty
    obtain ⟨inside, p2⟩ := Finset.mem_filter.mp member
    obtain ⟨left, right⟩ := Finset.mem_Ioo.mp inside
    exact ⟨m, left, right, p2⟩
  exact ⟨onSide count.1, onSide count.2⟩

#print axioms counts_at_height

end SpacedSixBudgets

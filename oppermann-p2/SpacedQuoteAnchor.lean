import SpacedQuoteRowBatch

namespace PromotedCutoff.SpacedQuoteProfile

open OppermannP2 HalfTerminalQuadratic Shared
open LegendreP2.FiniteSieve.SimdWords
open PromotedCutoff.SpacedReceipts
open SharpPacket (Prices)
open SparsePackedBudget (Contains Piece)
open PackedBudget (fieldProduct fieldProduct_at)
open private FeeWindow fees fees_at compare compare_at from SpacedQuotePayment
open private words words_at from UniformSparsePackedBudget


open private RoutedPayment.indices RoutedPayment.pieces from SpacedQuoteRowBatch

set_option maxRecDepth 4000

/-- An eligible stage supplies a cap on the unscaled physical quote. -/
def ReadAtCap (spacing last : ℕ) (keep : ℕ → Prop) (frames : ℕ → TerminalWords)
    (b : Budget) (cap : ℕ → ℕ) (k : ℕ) : Prop :=
  let x := feeAddress (b.lo-1) k 0
  ∃ i, i ≤ last ∧ keep i ∧ Restart.level 128 i ≤ k ∧
    2*Restart.level 128 i+(b.hi-400) ≤ 2*b.hi ∧
    rawOfferAt (frames i) x (rounding spacing i x) (b.hi-(b.lo-1)) ≤ (cap k : ℤ)

/-- A stage eligible at a physical address stays eligible when the same-width
cover moves to the right. Its unscaled quote cap stays valid. -/
theorem ReadAtCap.shift_of_charge {spacing last : ℕ} {keep : ℕ → Prop}
    {frames : ℕ → TerminalWords} {a b : Budget} {cap fee : ℕ → ℕ} {k : ℕ}
    (aPos : 0 < a.lo) (low : a.lo ≤ b.lo) (bounded : b.lo ≤ 33537)
    (high : a.hi ≤ b.hi) (span : a.hi-(a.lo-1)=b.hi-(b.lo-1))
    (quoted : ReadAtCap spacing last keep frames a cap k)
    (paid : cap k ≤ (b.hi-400)*fee (k+(b.lo-a.lo))) :
    ReadAt spacing last keep frames b fee (k+(b.lo-a.lo)) := by
  obtain ⟨i, available, kept, eligible, room, charge⟩ := quoted
  have addr : feeAddress (b.lo-1) (k+(b.lo-a.lo)) 0 = feeAddress (a.lo-1) k 0 := by
    unfold feeAddress
    omega
  refine ⟨i, available, kept, eligible.trans (Nat.le_add_right ..), ?_, ?_⟩
  · omega
  · rw [addr, ←span]
    exact charge.trans (by exact_mod_cast paid)


private def capPayable (cap : ℕ → ℕ) (r : Profile) (p : RoutedPayment) (i : ℕ) :
    Bool :=
  r.pieces.any (fun piece => decide (piece.1 ≤ p.offset+i ∧ p.offset+i < piece.1+piece.2)) &&
    decide (digit r.numerators (6*(p.offset+i)) ≤ cap (p.score+6*i))

def RoutedPayment.checkCap (last : ℕ) (bank : QuoteBank) (b : Budget) (fee : ℕ → ℕ)
    (p : RoutedPayment) : Bool :=
  match (bank p.stage p.group)[p.slot]? with
  | none => false
  | some r =>
      decide (0 < p.stage ∧ p.stage ≤ last ∧ Restart.level 128 p.stage ≤ p.score ∧
        2*Restart.level 128 p.stage+(b.hi-400) ≤ 2*b.hi ∧ r.span=b.hi-(b.lo-1) ∧
        p.offset+p.count ≤ r.count ∧ r.start+6*p.offset=feeAddress (b.lo-1) p.score 0) &&
        (RoutedPayment.indices p).all (capPayable fee r p)

theorem RoutedPayment.verifiedCap {last : ℕ} {bank : QuoteBank} {b : Budget}
    {cap : ℕ → ℕ} {frames : ℕ → TerminalWords} {p : RoutedPayment}
    (sound : BankSound 6 bank frames)
    (checked : p.checkCap last bank b cap=true) :
    Verified (ReadAtCap 6 last (fun _ => True) frames b cap) p.scores := by
  unfold RoutedPayment.checkCap at checked
  cases found : (bank p.stage p.group)[p.slot]? with
  | none => simp [found] at checked
  | some r =>
    rw [found, Bool.and_eq_true] at checked
    obtain ⟨bounds, every⟩ := checked
    obtain ⟨stagePos, available, eligible, room, span, extent, aligned⟩ := of_decide_eq_true bounds
    have physical : r.Sound 6 (frames p.stage) :=
      sound (group:=p.group) (List.mem_of_getElem? found)
    intro k covered
    obtain ⟨i, chosen, rfl⟩ := (UniformSparsePackedBudget.demand_at (by decide : 0<6)).1 covered
    refine ⟨p.stage, available, trivial, eligible.trans (Nat.le_add_right ..), room, ?_⟩
    obtain ⟨piece, known, first, past⟩ := chosen
    obtain ⟨j, selected, rfl⟩ := List.mem_map.mp known
    have same : i=j := by
      change j ≤ i at first
      change i < j+1 at past
      omega
    subst j
    have inWindow : i<p.count := List.mem_range.mp (List.mem_filter.mp selected).1
    have paid := List.all_eq_true.mp every i selected
    unfold capPayable at paid
    rw [Bool.and_eq_true, List.any_eq_true] at paid
    obtain ⟨⟨source, occurs, used⟩, charged⟩ := paid
    have ⟨sourceFirst, sourcePast⟩ := of_decide_eq_true used
    have quote := physical (i:=p.offset+i) (by omega) ⟨source, occurs, sourceFirst, sourcePast⟩
    have address : r.start+6*(p.offset+i)=feeAddress (b.lo-1) (p.score+6*i) 0 := by
      rw [Nat.mul_add]
      unfold feeAddress at aligned ⊢
      omega
    rw [rounding, ite_eq_right stagePos.ne']
    rw [address, span] at quote
    have price := of_decide_eq_true charged
    exact quote.trans (by exact_mod_cast price)

/-- The same exact cap word and covered-score mask serve all rows in a
same-width block. The cap stays on the physical address of the anchor row. -/
structure QuoteWindow where
  first : ℕ
  size : ℕ
  numerators : ℕ
  mask : ℕ

def QuoteWindow.cap (w : QuoteWindow) (k : ℕ) : ℕ :=
  digit w.numerators (k-w.first)

structure RawReceiptPage where
  window : QuoteWindow
  payments : List PaymentPage

def RawReceiptPage.check (last : ℕ) (bank : QuoteBank) (a : Budget) (p : RawReceiptPage) : Bool :=
  RunCover.contains (p.window.mask <<< p.window.first) (mergedScores (p.payments.map PaymentPage.scores)) &&
  p.payments.all (fun pack => pack.entries.all (RoutedPayment.checkCap last bank a p.window.cap))

theorem RawReceiptPage.verified {last : ℕ} {bank : QuoteBank} {a : Budget}
    {frames : ℕ → TerminalWords} {p : RawReceiptPage} (sound : BankSound 6 bank frames)
    (checked : p.check last bank a=true) :
    Verified (ReadAtCap 6 last (fun _ => True) frames a p.window.cap) (p.window.mask <<< p.window.first) := by
  obtain ⟨included, paid⟩ := Bool.and_eq_true_iff.mp checked
  have checked : Verified (ReadAtCap 6 last (fun _ => True) frames a p.window.cap)
      (mergedScores (p.payments.map PaymentPage.scores)) := by
    apply Verified.of_groups
    intro pack occurs
    obtain ⟨batch, member, rfl⟩ := List.mem_map.mp occurs
    apply Verified.of_groups
    intro score occurs
    obtain ⟨payment, found, rfl⟩ := List.mem_map.mp occurs
    exact payment.verifiedCap sound (List.all_eq_true.mp (List.all_eq_true.mp paid batch member) payment found)
  intro k covered
  exact checked k (RunCover.contains_at included covered)

structure SharedPayment where
  first : ℕ
  count : ℕ
  pieces : List Piece

def SharedPayment.scores (delta : ℕ) (w : QuoteWindow) (p : SharedPayment) : ℕ :=
  UniformSparsePackedBudget.demand 1 (w.first+p.first+delta) p.pieces

private def SharedPayment.paid (a b : Budget) (price : Prices) (w : QuoteWindow)
    (p : SharedPayment) : Option Bool :=
  compare p.count (b.hi-400) (ShiftRuns.slice p.first p.count w.numerators)
    (fees price (w.first+p.first+(b.lo-a.lo)) p.count) (words 1 p.pieces)

def SharedPayment.check (a b : Budget) (price : Prices) (w : QuoteWindow)
    (p : SharedPayment) : Bool :=
  decide (p.first+p.count ≤ w.size ∧ FeeWindow (b.hi-400) (w.first+p.first+(b.lo-a.lo)) p.count) &&
  p.pieces.all (fun piece => decide (piece.1+piece.2 ≤ p.count)) &&
  RunCover.contains (UniformSparsePackedBudget.demand 1 p.first p.pieces) w.mask &&
  (p.paid a b price w).getD false

theorem SharedPayment.verified {spacing last : ℕ} {keep : ℕ → Prop}
    {frames : ℕ → TerminalWords} {a b : Budget} {price : Prices} {w : QuoteWindow}
    {p : SharedPayment} (aPos : 0 < a.lo) (low : a.lo ≤ b.lo) (bounded : b.lo ≤ 33537)
    (high : a.hi ≤ b.hi) (span : a.hi-(a.lo-1)=b.hi-(b.lo-1))
    (anchor : Verified (ReadAtCap spacing last keep frames a w.cap) (w.mask <<< w.first))
    (checked : p.check a b price w=true) :
    Verified (ReadAt spacing last keep frames b (price.fee (b.hi-400)))
      (p.scores (b.lo-a.lo) w) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨_, window⟩, fits⟩, included⟩, paidCost⟩ := checked
  intro k belongs
  obtain ⟨i, chosen, eq⟩ := (UniformSparsePackedBudget.demand_at (by decide : 0<1)).1 belongs
  have live := live_of_pieces fits chosen
  have used : (UniformSparsePackedBudget.demand 1 p.first p.pieces).testBit (p.first+i)=true :=
    (UniformSparsePackedBudget.demand_at (by decide : 0<1)).2 ⟨i, chosen, by omega⟩
  have read := anchor (w.first+p.first+i) (by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
    constructor
    · exact decide_eq_true (by omega)
    · rw [Nat.add_assoc, Nat.add_sub_cancel_left]
      exact RunCover.contains_at included used)
  have accepted : p.paid a b price w = some true := by
    cases h : p.paid a b price w <;> simp_all
  have charged := compare_at live
    (by simpa only [Nat.one_mul] using words_at (by decide : 0<1) chosen) accepted
  rw [ShiftRuns.slice_digit live, fees_at window live] at charged
  have transfer := ReadAtCap.shift_of_charge (fee:=price.fee (b.hi-400))
    aPos low bounded high span read (by
      unfold QuoteWindow.cap
      rw [show w.first+p.first+i-w.first=p.first+i by omega,
        Nat.add_right_comm (w.first+p.first) i (b.lo-a.lo)]
      exact charged)
  rwa [show k=w.first+p.first+i+(b.lo-a.lo) by omega]

#print axioms RawReceiptPage.verified
#print axioms SharedPayment.verified

end PromotedCutoff.SpacedQuoteProfile

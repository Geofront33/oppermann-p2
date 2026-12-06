import SpacedQuoteArchive
import SpacedSeedQuotes

/-! An indexed payment certificate uses only the numerical quote bank.
The physical offers enter once, through the proof that the whole bank is sound. -/

namespace PromotedCutoff.SpacedQuoteProfile

open OppermannP2 HalfTerminalQuadratic Shared
open LegendreP2.FiniteSieve.SimdWords (digit)
open PromotedCutoff.SpacedReceipts
open SharpPacket (Prices)
open SparsePackedBudget (Contains Piece)
open private FeeWindow fees fees_at from SpacedQuotePayment

abbrev QuoteBank := ℕ → ℕ → List Profile

def indexedBank (banks : Array QuoteBank) (stage group : ℕ) : List Profile :=
  (banks[(stage-1)/8]?.getD (fun _ _ => [])) stage group

theorem indexedBank_prefix {banks : Array QuoteBank} {frames : ℕ → TerminalWords}
    (sound : BankSound 6 (indexedBank banks) frames) (size : ℕ) :
    BankSound 6 (indexedBank (banks.extract 0 size)) frames := by
  intro stage group r member
  unfold indexedBank at member
  rw [Array.getElem?_extract, Nat.sub_zero, Nat.zero_add] at member
  split at member
  · exact sound (stage:=stage) (group:=group) member
  · simp at member

structure RoutedPayment where
  stage : ℕ
  group : ℕ
  slot : ℕ
  offset : ℕ
  count : ℕ
  score : ℕ
  selection : ℕ

private def field (word index : ℕ) : ℕ := (word >>> (16*index)) % 65536

def RoutedPayment.decode (word : ℕ) : RoutedPayment :=
  ⟨field word 0, field word 1, field word 2, field word 3, field word 4, field word 5,
    word >>> 96⟩

private def RoutedPayment.indices (p : RoutedPayment) : List ℕ :=
  (List.range p.count).filter p.selection.testBit

private def RoutedPayment.pieces (p : RoutedPayment) : List Piece :=
  p.indices.map (fun i => (i,1))

def RoutedPayment.scores (p : RoutedPayment) : ℕ :=
  UniformSparsePackedBudget.demand 6 p.score p.pieces

private def payable (b : Budget) (fee : ℕ → ℕ) (r : Profile) (p : RoutedPayment) (i : ℕ) :
    Bool :=
  r.pieces.any (fun piece => decide (piece.1 ≤ p.offset+i ∧ p.offset+i < piece.1+piece.2)) &&
    decide (digit r.numerators (6*(p.offset+i)) ≤ (b.hi-400)*fee (p.score+6*i))

def RoutedPayment.checkWith (last : ℕ) (bank : QuoteBank) (b : Budget) (fee : ℕ → ℕ)
    (p : RoutedPayment) : Bool :=
  match (bank p.stage p.group)[p.slot]? with
  | none => false
  | some r =>
      decide (0 < p.stage ∧ p.stage ≤ last ∧ Restart.level 128 p.stage ≤ p.score ∧
        2*Restart.level 128 p.stage+(b.hi-400) ≤ 2*b.hi ∧ r.span=b.hi-(b.lo-1) ∧
        p.offset+p.count ≤ r.count ∧ r.start+6*p.offset=feeAddress (b.lo-1) p.score 0) &&
        p.indices.all (payable b fee r p)

def RoutedPayment.check (last : ℕ) (bank : QuoteBank) (b : Budget) (prices : Prices) :
    RoutedPayment → Bool :=
  RoutedPayment.checkWith last bank b (prices.fee (b.hi-400))

theorem RoutedPayment.verifiedWith {last : ℕ} {bank : QuoteBank} {b : Budget}
    {fees actual : ℕ → ℕ} {frames : ℕ → TerminalWords} {p : RoutedPayment}
    (sound : BankSound 6 bank frames)
    (agrees : ∀ i < p.count, fees (p.score+6*i) = actual (p.score+6*i))
    (checked : p.checkWith last bank b fees=true) :
    Verified (ReadAt 6 last (fun _ => True) frames b actual) p.scores := by
  unfold RoutedPayment.checkWith at checked
  cases found : (bank p.stage p.group)[p.slot]? with
  | none => simp [found] at checked
  | some r =>
    rw [found, Bool.and_eq_true] at checked
    obtain ⟨bounds, every⟩ := checked
    obtain ⟨stagePos, available, eligible, room, span, extent, aligned⟩ := of_decide_eq_true bounds
    have physical : r.Sound 6 (frames p.stage) :=
      sound (group:=p.group) (List.mem_of_getElem? found)
    apply Verified.on_progression (by decide : 0<6) available trivial eligible room
    intro i chosen
    obtain ⟨piece, known, first, past⟩ := chosen
    obtain ⟨j, selected, rfl⟩ := List.mem_map.mp known
    have same : i=j := by
      change j ≤ i at first
      change i < j+1 at past
      omega
    subst j
    have inWindow : i<p.count := List.mem_range.mp (List.mem_filter.mp selected).1
    have paid := List.all_eq_true.mp every i selected
    unfold payable at paid
    rw [Bool.and_eq_true, List.any_eq_true] at paid
    obtain ⟨⟨source, occurs, used⟩, charged⟩ := paid
    have ⟨sourceFirst, sourcePast⟩ := of_decide_eq_true used
    have quote := physical (i:=p.offset+i) (by omega) ⟨source, occurs, sourceFirst, sourcePast⟩
    have address : r.start+6*(p.offset+i)=feeAddress (b.lo-1) (p.score+6*i) 0 := by
      rw [Nat.mul_add]
      unfold feeAddress at aligned ⊢
      omega
    dsimp only
    rw [rounding, ite_eq_right stagePos.ne']
    rw [address, span] at quote
    have price := of_decide_eq_true charged
    rw [agrees i inWindow] at price
    exact quote.trans (by exact_mod_cast price)

theorem RoutedPayment.verified {last : ℕ} {bank : QuoteBank} {b : Budget} {prices : Prices}
    {frames : ℕ → TerminalWords} {p : RoutedPayment} (sound : BankSound 6 bank frames)
    (checked : p.check last bank b prices=true) :
    Verified (ReadAt 6 last (fun _ => True) frames b (prices.fee (b.hi-400))) p.scores :=
  p.verifiedWith sound (fun _ _ => rfl) checked

/-- Several 128-bit payment descriptions form one numerical input word.
Decoding remains inside the kernel's checked calculation. -/
structure PaymentPage where
  count : ℕ
  word : ℕ

def PaymentPage.entries (page : PaymentPage) : List RoutedPayment :=
  (List.range page.count).map (fun i => RoutedPayment.decode ((page.word >>> (128*i)) % 2^128))

def PaymentPage.scores (page : PaymentPage) : ℕ :=
  mergedScores (page.entries.map RoutedPayment.scores)

def PaymentPage.check (last : ℕ) (bank : QuoteBank) (b : Budget) (prices : Prices)
    (page : PaymentPage) : Bool :=
  page.entries.all (RoutedPayment.check last bank b prices)

theorem PaymentPage.verified {last : ℕ} {bank : QuoteBank} {b : Budget} {prices : Prices}
    {frames : ℕ → TerminalWords} {page : PaymentPage} (sound : BankSound 6 bank frames)
    (checked : page.check last bank b prices=true) :
    Verified (ReadAt 6 last (fun _ => True) frames b (prices.fee (b.hi-400))) page.scores := by
  apply Verified.of_groups
  intro mask occurs
  obtain ⟨p, member, rfl⟩ := List.mem_map.mp occurs
  exact p.verified sound (List.all_eq_true.mp checked p member)

theorem verified_pages {last : ℕ} {bank : QuoteBank} {b : Budget} {prices : Prices}
    {frames : ℕ → TerminalWords} {pages : List PaymentPage} (sound : BankSound 6 bank frames)
    (checked : pages.all (PaymentPage.check last bank b prices)=true) :
    Verified (ReadAt 6 last (fun _ => True) frames b (prices.fee (b.hi-400)))
      (mergedScores (pages.map PaymentPage.scores)) := by
  apply Verified.of_groups
  intro mask occurs
  obtain ⟨page, member, rfl⟩ := List.mem_map.mp occurs
  exact page.verified sound (List.all_eq_true.mp checked page member)

/-- All payments in a page share the same already checked fee word.
The price array is looked up once instead of once at every funded score. -/
structure FundedPage where
  first : ℕ
  size : ℕ
  prices : ℕ
  payments : List PaymentPage

private def FundedPage.fee (page : FundedPage) (k : ℕ) : ℕ :=
  digit page.prices (k-page.first)

private abbrev FundedPage.covers (page : FundedPage) (p : RoutedPayment) : Prop :=
  page.first ≤ p.score ∧ p.score+6*(p.count-1) < page.first+page.size

def FundedPage.check (last : ℕ) (bank : QuoteBank) (b : Budget) (prices : Prices)
    (page : FundedPage) : Bool :=
  decide (FeeWindow (b.hi-400) page.first page.size) &&
    (page.prices == fees prices page.first page.size) &&
    page.payments.all (fun pack => pack.entries.all
      (fun p => decide (page.covers p) && p.checkWith last bank b page.fee))

def FundedPage.scores (page : FundedPage) : ℕ :=
  mergedScores (page.payments.map PaymentPage.scores)

theorem FundedPage.verified {last : ℕ} {bank : QuoteBank} {b : Budget} {prices : Prices}
    {frames : ℕ → TerminalWords} {page : FundedPage} (sound : BankSound 6 bank frames)
    (checked : page.check last bank b prices=true) :
    Verified (ReadAt 6 last (fun _ => True) frames b (prices.fee (b.hi-400))) page.scores := by
  simp only [FundedPage.check, Bool.and_eq_true] at checked
  obtain ⟨⟨window, equal⟩, every⟩ := checked
  apply Verified.of_groups
  intro mask occurs
  obtain ⟨pack, member, rfl⟩ := List.mem_map.mp occurs
  apply Verified.of_groups
  intro score selected
  obtain ⟨p, within, rfl⟩ := List.mem_map.mp selected
  obtain ⟨windowFits, paid⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp every pack member) p within)
  refine p.verifiedWith sound ?_ paid
  intro i live
  obtain ⟨first, past⟩ := of_decide_eq_true windowFits
  have bound := Nat.mul_le_mul_left 6 (show i ≤ p.count-1 by omega)
  have idx : p.score+6*i-page.first < page.size := by omega
  rw [FundedPage.fee, beq_iff_eq.mp equal, fees_at (of_decide_eq_true window) idx,
    Nat.add_sub_of_le ?_]
  omega

theorem verified_funded_pages {last : ℕ} {bank : QuoteBank} {b : Budget} {prices : Prices}
    {frames : ℕ → TerminalWords} {pages : List FundedPage} (sound : BankSound 6 bank frames)
    (checked : pages.all (FundedPage.check last bank b prices)=true) :
    Verified (ReadAt 6 last (fun _ => True) frames b (prices.fee (b.hi-400)))
      (mergedScores (pages.map FundedPage.scores)) := by
  apply Verified.of_groups
  intro mask occurs
  obtain ⟨page, member, rfl⟩ := List.mem_map.mp occurs
  exact page.verified sound (List.all_eq_true.mp checked page member)

theorem checked_cons {α : Type} {test : α → Bool} {head : α} {tail : List α}
    (first : test head=true) (others : tail.all test=true) :
    (head::tail).all test=true :=
  Bool.and_eq_true_iff.mpr ⟨first, others⟩

theorem verified_seed_chunks {last : ℕ} {b : Budget} {prices : Prices}
    {frames : ℕ → TerminalWords} {seedFrame : Packed.Frame} {chunks : List SeedChunk}
    (initial : frames 0=Rebate.seed 400 seedFrame.hard)
    (checked : chunks.all (fun chunk => chunk.check seedFrame b prices)=true) :
    Verified (ReadAt 6 last (fun _ => True) frames b (prices.fee (b.hi-400)))
      (mergedScores (chunks.map SeedChunk.scores)) := by
  apply Verified.of_groups
  intro mask occurs
  obtain ⟨chunk, member, rfl⟩ := List.mem_map.mp occurs
  exact SeedChunk.verified trivial initial (List.all_eq_true.mp checked chunk member)

#print axioms verified_pages
#print axioms verified_funded_pages

end PromotedCutoff.SpacedQuoteProfile

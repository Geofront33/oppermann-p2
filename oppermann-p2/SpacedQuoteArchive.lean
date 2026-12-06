import SpacedQuotePayment
import SpacedReadCoverage

namespace PromotedCutoff.SpacedQuoteProfile

open OppermannP2 HalfTerminalQuadratic Shared
open LegendreP2.FiniteSieve.SimdWords (digit)
open PromotedCutoff.SpacedReceipts
open SparsePackedBudget (Contains)
open SparseMarkedAddress (roundMultiple)
open LatticeReplayBoundary (atTape)
open SharpPacket (Prices)

/-- The meaning of a numeric profile can be passed to a row proof without
importing the physical tape that certifies it. -/
def Profile.Sound (r : Profile) (spacing : ℕ) (words : TerminalWords) : Prop :=
  ∀ {i}, i<r.count → Contains r.pieces i →
    rawOfferAt words (r.start+spacing*i) (roundMultiple spacing (r.start+spacing*i)) r.span ≤
      digit r.numerators (spacing*i)

theorem Profile.sound_of_checked {r : Profile} {spacing stage : ℕ} {tape : RestartRunBlock.Tape}
    (checked : r.check spacing tape=true) : r.Sound spacing (atTape stage tape) :=
  fun live chosen => Profile.accepted live chosen checked

def BankSound (spacing : ℕ) (bank : ℕ → ℕ → List Profile)
    (frames : ℕ → TerminalWords) : Prop :=
  ∀ {stage group r}, r ∈ bank stage group → r.Sound spacing (frames stage)

/-- A certificate for the selected stages also certifies the same bank in
any replay with those states. Empty stages need no tape equality. -/
theorem BankSound.transport {spacing : ℕ} {bank : ℕ → ℕ → List Profile}
    {localFrames globalFrames : ℕ → TerminalWords}
    (known : BankSound spacing bank localFrames)
    (agrees : ∀ {stage group r}, r ∈ bank stage group → globalFrames stage = localFrames stage) :
    BankSound spacing bank globalFrames := by
  intro stage group r member
  rw [agrees member]
  exact known member

def groupedBank (first : ℕ) (tape : List (List (List Profile))) (stage group : ℕ) :
    List Profile :=
  if stage < first then [] else (((tape[stage-first]?).getD [])[group]?).getD []

theorem groupedBank_stage {first stage group : ℕ} {tape : List (List (List Profile))}
    {r : Profile} (member : r ∈ groupedBank first tape stage group) :
    first ≤ stage ∧ stage-first < tape.length := by
  have lower : first ≤ stage := by
    by_contra! outside
    simp [groupedBank, outside] at member
  refine ⟨lower, ?_⟩
  by_contra! outside
  simp [groupedBank, not_lt_of_ge lower, List.getElem?_eq_none_iff.mpr outside] at member

theorem BankSound.of_grouped {spacing first : ℕ} {tape : List (List (List Profile))}
    {frames : ℕ → TerminalWords}
    (checked : ∀ index (stageFits : index<tape.length) group (groupFits : group<tape[index].length)
        {r}, r ∈ tape[index][group] → r.Sound spacing (frames (first+index))) :
    BankSound spacing (groupedBank first tape) frames := by
  intro stage group r member
  obtain ⟨lower, live⟩ := groupedBank_stage member
  have inside : group < tape[stage-first].length := by
    by_contra! outside
    simp [groupedBank, not_lt_of_ge lower, live, List.getElem?_eq_none_iff.mpr outside] at member
  have selected : r ∈ tape[stage-first][group] := by
    simpa [groupedBank, not_lt_of_ge lower, live, inside] using member
  have sound : r.Sound spacing (frames (first+(stage-first))) :=
    checked (stage-first) live group inside selected
  rw [Nat.add_sub_of_le lower] at sound
  intro i liveSlot chosen
  exact @sound i liveSlot chosen

/-- Use a certified numeric profile for the marked scores in a payment.
Both eligibility inequalities need checking only at the start of the payment. -/
theorem Payment.reads_from_profile {spacing last stage : ℕ} {keep : ℕ → Prop}
    {frames : ℕ → TerminalWords} {r : Profile} {p : Payment} {prices : Prices} {b : Budget}
    (spacingPos : 0 < spacing) (stagePos : stage ≠ 0)
    (available : stage ≤ last) (kept : keep stage)
    (eligible : Restart.level 128 stage ≤ p.score)
    (room : 2*Restart.level 128 stage+(b.hi-400) ≤ 2*b.hi)
    (aligned : r.start+spacing*p.start=feeAddress (b.lo-1) p.score 0)
    (spanEq : r.span=b.hi-(b.lo-1))
    (fits : p.pieces.all (fun part => decide (part.1+part.2 ≤ p.count))=true)
    (paid : p.check spacing (b.hi-400) r prices=true)
    (verified : r.Sound spacing (frames stage)) :
    Verified (ReadAt spacing last keep frames b (prices.fee (b.hi-400)))
      (UniformSparsePackedBudget.demand spacing p.score p.pieces) := by
  apply Verified.on_progression spacingPos available kept eligible room
  intro i chosen
  obtain ⟨live, included, charged⟩ := Payment.paidAt (live_of_pieces fits chosen) chosen paid
  have quote := verified live included
  have addr : r.start+spacing*(p.start+i)=feeAddress (b.lo-1) (p.score+spacing*i) 0 := by
    rw [Nat.mul_add]
    unfold feeAddress at aligned ⊢
    omega
  dsimp only
  rw [rounding, ite_eq_right stagePos]
  rw [addr, spanEq] at quote
  exact quote.trans (by exact_mod_cast charged)

#print axioms Payment.reads_from_profile

end PromotedCutoff.SpacedQuoteProfile

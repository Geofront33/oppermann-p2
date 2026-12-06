import EarlyMarkedQuotes
import MarkedAddressLattice
import PromotedCountBound

namespace PromotedCutoff.SpacedReceipts

open OppermannP2 HalfTerminalQuadratic Shared HalfJoint HalfTerminalFive
open LegendreP2 FiniteSieve
open LegendreP2.Joint (hits)
open LegendreP2.MarkBuckets (bucket)
open SieveMass (halfInterval)
open EarlyMarkedQuotes

def rounding (spacing stage address : ℕ) : ℕ :=
  if stage = 0 then address else SparseMarkedAddress.roundMultiple spacing address

theorem rounding_bounds {spacing : ℕ} (positive : 0 < spacing)
    (stage : ℕ) {address : ℕ} (live : address ≤ terminalHigh) :
    address ≤ rounding spacing stage address ∧ rounding spacing stage address ≤ terminalHigh := by
  by_cases initial : stage = 0
  · simp [rounding, initial, live]
  · obtain ⟨before, fits, _⟩ := SparseMarkedAddress.roundMultiple_bounds positive live
    simpa [rounding, initial] using And.intro before fits

/-- One replay supplies every row and both half-intervals with certified states. -/
def StateFamily (frames : ℕ → TerminalWords) (last : ℕ) (keep : ℕ → Prop) : Prop :=
  ∀ {n A lower stage}, stage ≤ last → keep stage →
    (∀ i x, x ∈ halfInterval n A → (hits (Layout.block (128+i)) x).card ≤ 34) →
    (∀ {d s}, TerminalCell lower (Layout.prior 128) d s →
      hardMass Grid.Q n A d (Layout.prior 128) ≤ seed.pos s ∧
      -hardMass Grid.Q n A d (Layout.prior 128) ≤ seed.neg s) →
    Restart.StateSound 128 400 n A lower stage (frames stage)

def ReadAt (spacing last : ℕ) (keep : ℕ → Prop) (frames : ℕ → TerminalWords)
    (b : Budget) (fee : ℕ → ℕ) (k : ℕ) : Prop :=
  let x := feeAddress (b.lo-1) k 0
  ∃ i, i ≤ last ∧ keep i ∧ Restart.level 128 i ≤ k ∧
    2*Restart.level 128 i+(b.hi-400) ≤ 2*b.hi ∧
    rawOfferAt (frames i) x (rounding spacing i x) (b.hi-(b.lo-1)) ≤
      (((b.hi-400)*fee k:ℕ):ℤ)

/-- A row only supplies a base bound, a reciprocal-prime cost bound, and the
certified state and read address for each marked score. -/
structure Receipt (spacing last : ℕ) (keep : ℕ → Prop) (frames : ℕ → TerminalWords)
    (b : Budget) (fee : ℕ → ℕ) : Prop where
  base : (b.base:ℤ) ≤ -seed.neg (33536-(b.lo-1))
  funded : (∑ p∈bucket 1792 (b.hi-400), (fee (smallScore p):ℝ)/p) ≤ b.debit
  reads : ∀ k, 1792 ≤ k → k < b.hi-400 →
    ReadAt spacing last keep frames b fee k

theorem Receipt.scaled {spacing last n reserve : ℕ} {keep : ℕ → Prop}
    {frames : ℕ → TerminalWords} {b : Budget} {fee : ℕ → ℕ}
    (receipt : Receipt spacing last keep frames b fee) (positive : 0 < spacing)
    (states : StateFamily frames last keep) (ready : Restart.ready b)
    (band : InFiniteScore b.lo b.hi n)
    (room : b.debit+squareWordsOdd b.lo b.hi 14 (b.hi-400) Grid.Q+reserve ≤
      grossWord b.base b.hi (b.hi-400)) :
    ScaledTentCountAt reserve (b.hi-400) (b.hi-1200) n :=
  with_selected_address_quotes ready band (rounding_bounds positive) receipt.reads
    (fun _ available kept hitBound atSeed => states available kept hitBound atSeed)
    (fun large seedBound quote =>
      Restart.count_at_of_ready_fee_mass large ready band room seedBound fee receipt.base receipt.funded quote)

#print axioms Receipt.scaled

end PromotedCutoff.SpacedReceipts

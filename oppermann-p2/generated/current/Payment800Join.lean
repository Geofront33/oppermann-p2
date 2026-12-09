import Payment800Endpoints
import Payment800Mass
import Payment800Count

/-! Row-independent payment for the fixed-stage zero-trim height band.
The physical proof must supply only the common-word quote and its rough
base. Numeric checking is on the common word functions. -/

namespace OppermannP2.FiniteFeeChord.Zero800.Fixed

open FourierRadixCertificate Finset LegendreP2
open LegendreP2.FiniteSieve (smallScore)
open HalfJoint (localFee)
open HalfTerminalFive (TentCountAt)
open SievePointwise (halfSupport)

theorem paymentRatesMatch :
    rateWord=packBits 128 16 (clippedRates tailSupport (fun j=>reciprocalTicks (headSplit+j))) :=
  rates_match

theorem projected_eq_paymentTail {tail : ℕ→ℕ} {i : ℕ} (inside : i ≤ maxRow)
    (words : tailWord=packBits 128 16 (reversedWords tailSupport tail))
    (carryFree : pack 1 16 (clippedRates tailSupport (fun j=>reciprocalTicks (headSplit+j)))*
      pack 1 16 (reversedWords tailSupport tail)<2^128) :
    projected i=tailPrincipalPart headSplit (rowHeight i-headSplit) (tailOffset i) tail := by
  have product : tailProduct 128 16 tailSupport tail (fun j=>reciprocalTicks (headSplit+j))=productWord := by
    unfold tailProduct
    rw [←paymentRatesMatch,←words,Nat.mul_comm,exact_product]
  have readout := actualTailPrincipal_eq_radix inside carryFree
  rw [product] at readout
  exact readout

theorem countFromFixedStagePayments {n tailBound : ℕ} {head0 head1 : ℕ→ℕ→ℕ} {tail : ℕ→ℕ}
    (start : 2^524 ≤ n^2+2*n) (finish : n^2+2*n < 2^800)
    (words : tailWord=packBits 128 16 (reversedWords tailSupport tail))
    (carryFree : pack 1 16 (clippedRates tailSupport (fun j=>reciprocalTicks (headSplit+j)))*
      pack 1 16 (reversedWords tailSupport tail)<2^128)
    (tailMax : ∀ j < tailSupport,tail j ≤ tailBound)
    (headLeft : ∀ i ≤ maxRow,endpointCost800 (head0 i) ≤ (fixedRowBill i).headFirst)
    (headRight : ∀ i ≤ maxRow,endpointCost800 (head1 i) ≤ (fixedRowBill i).headLast)
    (variation : ∀ i ≤ maxRow,allTailVariation tailSupport tailFallUpper tailRiseUpper tail+
      headEdge headSplit tailFallUpper tailRiseUpper tailBound (head0 i) (head1 i) ≤ (fixedRowBill i).variation)
    (rough : ∀ i ≤ maxRow, InFiniteScore (rowLo i) (rowHeight i) n → ∀ a, a=n^2 ∨ a=n*(n+1) →
      (baseAmount:ℝ) ≤ (Grid.Q:ℝ)/HalfJoint.width n*
        ∑ m∈halfSupport n a ((2:ℝ)^14),HalfGreaves.peakWeight n a m)
    (quote : ∀ i ≤ maxRow, InFiniteScore (rowLo i) (rowHeight i) n →
      ∀ {a p : ℕ}, a=n^2 ∨ a=n*(n+1) → p.Prime → 2^14 ≤ p →
      (p:ℝ) < Cutpoints.edge (rowHeight i) →
      (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*
        localFee n a p (2^14:ℕ) (2*rowHeight i:ℕ) (rowHeight i)/(rowHeight i) ≤
        fee (fixedRowBill i).first ((fixedRowBill i).first+(fixedRowBill i).steps)
          (head0 i) (head1 i) tail i (smallScore p)) :
    TentCountAt fixedCountDivisor n := by
  obtain ⟨i,inside,rowHyp⟩ := zeroPaymentRow start finish
  obtain ⟨lo,hi,pos⟩ := fixedRowBill_live inside
  have moment := (projected_eq_paymentTail inside words carryFree).symm.le
  have debit := zeroFeeMass800 inside lo hi pos tailMax (headLeft i inside) (headRight i inside)
    (variation i inside) moment
  exact countOfZeroQuote inside rowHyp (by decide) (by decide +kernel)
    (rough i inside rowHyp) (quote i inside rowHyp) debit (checkedFixedPaymentRoom inside)

#print axioms countFromFixedStagePayments

end OppermannP2.FiniteFeeChord.Zero800.Fixed

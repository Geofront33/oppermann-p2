import OppermannP2.HalfJointFirstPrices

/-! Arithmetic for the first row using the existing refined sieve trace. -/

namespace OppermannP2.HalfJoint.FirstRefinedPrices

open LegendreP2 FiniteSieve BuchstabRead
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def quotes : Words := jointFeeQuotes% "joint-first-refined-fees.bin"

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 9976 (0,0) (271040005268,319358814390) :=
  jointFeeScan% suffixInput, "joint-first-refined-fees.bin"

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = 102333970397 := by
  decide +kernel

theorem word_checked : markWord 16 12792 price = 421723778819 :=
  (FirstPrices.word_of_scan suffix_checked small_checked).trans (by decide +kernel)

theorem margin :
    grossWord firstBase 13128 12792 -
      (421723778819 + squareWords 13000 13128 16 12792 Grid.Q) = 63414372 ∧
    421723778819 + squareWords 13000 13128 16 12792 Grid.Q <
      grossWord firstBase 13128 12792 := by
  decide +kernel

theorem holdsAt_of_checked_quotes (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13000 13128 n)
    (fee : ∀ a, a=n^2 ∨ a=n*(n+1) → ∀ p : ℕ, p.Prime → 2^16 ≤ p →
      (p:ℝ) < Cutpoints.edge 12792 →
      (p:ℝ)*((Grid.Q:ℝ)/width n)*localFee n a p (2^16) 26256 12792/12792 ≤
        price (smallScore p)) : HoldsAt n :=
  FirstPrices.holdsAt_of_price_budget theta root row fee word_checked margin.2

#print axioms word_checked
#print axioms holdsAt_of_checked_quotes

end OppermannP2.HalfJoint.FirstRefinedPrices

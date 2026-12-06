import OppermannP2.HalfTerminalSharedQuote
import OppermannP2.HalfTerminalSharedHitLimit
import OppermannP2.HalfTerminalFiveCenteredCost

/-! The same integer comparison closes a row at either end of the shared
finite sieve. The hard seed, marked reads and the reciprocal-prime sum can
be certified independently. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Cutpoints (edge)
open HalfTerminalFive (centeredDebit marked_readout_centered)
open HalfGreaves (peakWeight)
open HalfGreaves.Recurrence (multiples hardWeight)
open LegendreP2.Joint (marked)
open SievePointwise (halfSupport)
open private rough_support from OppermannP2.HalfJointFee

theorem holdsAt_of_quotes {n lo hi base : ℕ} (band : InFiniteScore lo hi n)
    (large : 511 ≤ n) (loBig : 513 ≤ lo) (span : hi ≤ lo+128) (live : 3680 ≤ hi)
    (fees : ℕ → ℕ)
    (hard : ∀ A, A = n^2 ∨ A = n*(n+1) →
      (base:ℝ) ≤ hardMass Grid.Q n A 1 (8192:ℕ).primesBelow)
    (quotes : ∀ A, A = n^2 ∨ A = n*(n+1) → ∀ p : ℕ, p.Prime → 8192 ≤ p → (p:ℝ)<edge (hi-480:ℕ) →
      (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p 8192 (2*hi:ℕ) (hi-480:ℕ)/(hi-480:ℕ) ≤ fees (smallScore p))
    (margin : centeredDebit (hi-480) fees + squareWords lo hi 13 (hi-480) Grid.Q < grossWord base hi (hi-480)) :
    HoldsAt n := by
  refine holdsAt_of_row_words (bits:=13) large loBig span (by decide) (by omega) (by omega)
    (by omega) (by omega) band ?_ ?_ margin
  · intro A side
    have convert : hardMass Grid.Q n A 1 (8192:ℕ).primesBelow =
        (Grid.Q:ℝ)/«width» n*∑ m ∈ halfSupport n A ((2:ℝ)^13), peakWeight n A m := by
      rw [show (2:ℝ)^13 = ((8192:ℕ):ℝ) by norm_num, rough_support, sum_filter]
      simp [hardMass, signed, sign, multiples, hardWeight, div_eq_mul_inv]
    exact (hard A side).trans_eq convert
  · intro A side
    rw [show (2:ℝ)^13 = 8192 by norm_num]
    exact marked_readout_centered (by omega : 3200 ≤ hi-480) fees
      (fun m hm => (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1) (quotes A side)

#print axioms hits_le
#print axioms holdsAt_of_quotes

end OppermannP2.HalfTerminalQuadratic.Shared

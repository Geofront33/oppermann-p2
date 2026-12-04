import OppermannP2.Basic
import OppermannP2.Finite
import OppermannP2.TailMargin
import OppermannP2.DyadicBand
import OppermannP2.InitialCoverage
import OppermannP2.InitialWideFrontier
import OppermannP2.InitialLastWindowExtension
import OppermannP2.InitialCertificate.PrimeOrderPilot
import OppermannP2.HalfWheel
import OppermannP2.HalfBlock
import OppermannP2.HalfTableD9
import OppermannP2.D9Ledger
import OppermannP2.HalfTablePacked
import OppermannP2.Analytic.AdaptiveWords
import OppermannP2.Analytic.AdaptiveWindow
import OppermannP2.Analytic.AdaptiveFirstRectangle
import OppermannP2.Analytic.BrunDifferencing
import OppermannP2.Analytic.BrunLagDyadic
import OppermannP2.Analytic.BrunRectangle
import OppermannP2.Analytic.BrunFourier
import OppermannP2.Analytic.BrunBudget
import OppermannP2.Analytic.BrunMarkedAdapter
import OppermannP2.Analytic.ExplicitPrimeEstimates
import OppermannP2.Analytic.ExplicitChebyshevTail
import OppermannP2.Analytic.ExplicitChebyshevButhe
import OppermannP2.Analytic.ButheTransfer
import OppermannP2.Analytic.HalfTentRectangle
import OppermannP2.Analytic.PairOccupancy
import OppermannP2.Analytic.PrimeMass
import OppermannP2.Analytic.TailEarlyRows
import OppermannP2.Analytic.TailEarlyArchive
import OppermannP2.Analytic.TailEnvelope
import OppermannP2.Analytic.TailFloor
import OppermannP2.Analytic.TailModel
import OppermannP2.Analytic.Volume
import LegendreP2.DyadicSpacing
import LegendreP2.DyadicSquarefree

namespace OppermannP2

/-- Join the last finite band to the D9 tail. Band conclusions are supplied by
the analytic proof and numerical replay documented in `PROOF.md`. -/
theorem target_of_completed_bands
    (beforeQuadratic : ∀ n : ℕ, 2 ≤ n → (n + 1) ^ 32 ≤ (2 : ℕ) ^ 7703 → HoldsAt n)
    (quadratic : ∀ n, InFiniteScore 30812 31552 n → HoldsAt n)
    (location : ∀ n : ℕ, 2 ^ 1972 ≤ ((n + 1) ^ 2 - 1) ^ 4 →
      ((n + 1) ^ 2 - 1) ^ 4 < 2 ^ 1982 → HoldsAt n)
    (tail : ∀ n : ℕ, 2 ^ 1982 ≤ ((n + 1) ^ 2 - 1) ^ 4 → HoldsAt n) :
    Target := by
  intro n hn
  apply finite_and_binary_tail (height := 493) _ _ hn
  · intro m hm upper
    rw [show (493 : ℕ) * 64 = 31552 by rfl] at upper
    exact quadratic_extend_finite_range beforeQuadratic quadratic hm upper
  · intro m lower
    have score := (quarter_score_le_iff _ 493).mpr lower
    rw [show 4 * (493 : ℕ) = 1972 by rfl] at score
    exact quarter_score_extend_lower location tail score

end OppermannP2

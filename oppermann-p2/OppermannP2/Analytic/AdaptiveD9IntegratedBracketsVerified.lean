import OppermannP2.Analytic.AdaptiveD9IntegratedBrackets
import OppermannP2.Analytic.CompactThetaVerified

/-! Discharge both analytic inputs of the integrated D9 bracket transfer. -/

namespace OppermannP2.AdaptiveD9IntegratedBrackets

open Finset LegendreP2 DyadicRosserSchedule BlockSieve Rosser.Groups AdaptiveWords
open AdaptiveReplay (Orders primePrefix rows)
open AdaptiveSupport (Brackets)
open TailA8Repriced.NoFinitePsi (hybridPacket)

theorem verified_brackets (orders : Orders) {v : ℕ} (cap : v ≤ 280) :
    Brackets (primePrefix v) (rows orders v) :=
  brackets TailPrimeInputsRH.rh CompactThetaCount.theta4 orders cap

theorem verified_step_coefficients {v order : ℕ} (cap : v ≤ 280) (legal : order < 18) :
    (∀ i ∈ range (order+1), coeff (bucket v) i ≤ value ((hybridPacket v).ell i)) ∧
    (V (bucket v))⁻¹ ≤ value (hybridPacket v).rho ∧
    (-1:ℝ)^order * (partialSum (bucket v) order - V (bucket v)) ≤
      value ((hybridPacket v).fail (order+1)) :=
  step_coefficients TailPrimeInputsRH.rh CompactThetaCount.theta4 cap legal

theorem verified_first_repriced_coefficient : coeff (bucket 101) 1 ≤ value 2877313814877 :=
  first_repriced_coefficient TailPrimeInputsRH.rh CompactThetaCount.theta4

#print axioms verified_brackets
#print axioms verified_step_coefficients
#print axioms verified_first_repriced_coefficient

end OppermannP2.AdaptiveD9IntegratedBrackets

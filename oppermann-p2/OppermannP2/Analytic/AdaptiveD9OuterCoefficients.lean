import OppermannP2.Analytic.AdaptiveCoefficients
import LegendreP2.DyadicOuterPacketRange

/-! The archived pair recurrence changes from the local signed prime bound
at score 248 to the global D4 packet at score 249. -/

namespace OppermannP2.AdaptiveD9OuterCoefficients

open Finset LegendreP2 BlockSieve Rosser.Groups DyadicRosserSchedule AdaptiveWords
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem packet_sound (theta : Theta4) (root : ThetaRoot) {v : ℕ} (hi : v ≤ 386) :
    (widePacket v).Sound (bucket v) := by
  by_cases early : v ≤ 248
  · rw [widePacket,ite_eq_left early]
    exact AdaptiveCoefficients.packet_sound root early
  · rw [widePacket,ite_eq_right early,bucket,ite_eq_right (by omega : ¬v≤40)]
    exact (show v-1+1=v by omega) ▸ outerPacket_sound theta (k:=v-1) (by omega) (by omega)

theorem step_coefficients (theta : Theta4) (root : ThetaRoot) {v order : ℕ}
    (hv : v ≤ 386) (ho : order < 18) :
    (∀ i ∈ range (order+1), coeff (bucket v) i ≤ value ((widePacket v).ell i)) ∧
    (V (bucket v))⁻¹ ≤ value (widePacket v).rho ∧
    (-1:ℝ)^order * (partialSum (bucket v) order - V (bucket v)) ≤
      value ((widePacket v).fail (order+1)) := by
  have sound := packet_sound theta root hv
  exact ⟨fun i hi => sound.coeff i (by have := mem_range.mp hi; omega),
    sound.product, sound.failure order ho⟩

#print axioms step_coefficients

end OppermannP2.AdaptiveD9OuterCoefficients

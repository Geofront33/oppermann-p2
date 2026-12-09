import ResidualPacket
import CoupledDenseReadback

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2.FiniteSieve
open OppermannP2.HalfTerminalQuadratic (terminalHigh)

theorem ControlsAt.validCoefficients {input : StepInput} {i : ℕ} {center prev cap : ℤ} {g : Group}
    (h : ControlsAt (controlMasks input) i (stageResiduals center prev cap g.score i)) :
    ValidCoefficients input i center prev cap g := by
  refine ⟨h.nextUp, h.nextNeg, ?_, ?_, ?_⟩
  · intro live
    refine ⟨?_, ?_⟩
    · simpa only [controlMasks, stageResiduals, ite_eq_left live, PlaneAt, CoefficientAt] using h.linearDrift
    · simpa only [controlMasks, stageResiduals, ite_eq_left live, PlaneAt, CoefficientAt] using h.linearFallback
  · intro live
    have first : latticeAddress i+g.score ≤ terminalHigh := by omega
    refine ⟨?_, ?_⟩
    · simpa only [controlMasks, stageResiduals, ite_eq_left first, PlaneAt, CoefficientAt] using h.subtractDrift
    · simpa only [controlMasks, stageResiduals, ite_eq_left first, PlaneAt, CoefficientAt] using h.subtractFallback
  · intro live
    refine ⟨?_, ?_⟩
    · simpa only [controlMasks, stageResiduals, ite_eq_left live, PlaneAt, CoefficientAt] using h.quadraticDrift
    · simpa only [controlMasks, stageResiduals, ite_eq_left live, PlaneAt, CoefficientAt] using h.quadraticFallback

theorem validCoefficients_of_packet {control : StepInput} {center prev cap : ℤ} {g : Group}
    (checked : checkPacket 11 latticeLength (controlMasks control)
      (stageResiduals center prev cap g.score) = true) :
    ∀ i<latticeLength, ValidCoefficients control i center prev cap g := by
  intro _ hi
  exact (checkPacket_at (by decide) hi checked).validCoefficients

#print axioms validCoefficients_of_packet

end OppermannP2.CoupledLattice.Packed

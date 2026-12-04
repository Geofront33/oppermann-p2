import OppermannP2.FiniteTerminalHead.FirstNineActualTail
import OppermannP2.HalfTerminalQuadraticRebate800StageCoverage

namespace OppermannP2.HalfTerminalQuadratic.Rebate800StageReads

open Rebate800RightEndpoints.FirstNineActualBands (stageWords head_evidence)
open Rebate800FeeData.FirstNineActualTail in
open private words_valid from OppermannP2.FiniteTerminalHead.FirstNineActualBands in
theorem first_nine : CoveredStages 25000 0 9 := by
  intro n i inside A side stage _ early
  let j : Fin 9 := ⟨stage,early⟩
  obtain ⟨large,fit,ceiling⟩ := row_inputs inside
  refine ⟨stageWords j,words_valid large fit inside ceiling side j,⟨?_,?_⟩⟩
  · intro k low high used
    exact head_evidence j low high used
  · intro run used atStage k low high
    have earlyStage : run.bounds.stage<9 := atStage ▸ early
    have same : (⟨run.bounds.stage,earlyStage⟩ : Fin 9) = j := Fin.ext atStage
    simpa only [same] using Rebate800FeeData.FirstNineActualTail.read used earlyStage low high

#print axioms first_nine

end OppermannP2.HalfTerminalQuadratic.Rebate800StageReads

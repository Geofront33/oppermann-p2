import OppermannP2.FiniteTerminalHead.FirstNineCoverage
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch10To22

namespace OppermannP2.HalfTerminalQuadratic.Rebate800StageReads

theorem first_twenty_three : CoveredStages 25000 0 23 :=
  ((first_nine.restrict (by decide) (by decide) : CoveredStages 25000 0 7).append
    Rebate800OrdinaryScanReads6To10.covered).append Rebate800OrdinaryScanBatch10To22.covered

#print axioms first_twenty_three

end OppermannP2.HalfTerminalQuadratic.Rebate800StageReads

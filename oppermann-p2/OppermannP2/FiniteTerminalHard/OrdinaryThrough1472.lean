import OppermannP2.FiniteTerminalHard.OrdinaryThrough1408

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1472

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 1408, 64, 8 from OrdinaryThrough1408.output

theorem agrees : HardAgrees 1472 output :=
  packedHardScan_sound (first:=1408) (length:=64) OrdinaryThrough1408.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1472

import OppermannP2.FiniteTerminalHard.OrdinaryThrough1344

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1408

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 1344, 64, 8 from OrdinaryThrough1344.output

theorem agrees : HardAgrees 1408 output :=
  packedHardScan_sound (first:=1344) (length:=64) OrdinaryThrough1344.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1408

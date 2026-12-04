import OppermannP2.FiniteTerminalHard.OrdinaryThrough2048

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough2112

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 2048, 64, 8 from OrdinaryThrough2048.output

theorem agrees : HardAgrees 2112 output :=
  packedHardScan_sound (first:=2048) (length:=64) OrdinaryThrough2048.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough2112

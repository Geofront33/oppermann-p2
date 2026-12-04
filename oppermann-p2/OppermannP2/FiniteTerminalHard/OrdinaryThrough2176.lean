import OppermannP2.FiniteTerminalHard.OrdinaryThrough2112

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough2176

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 2112, 64, 8 from OrdinaryThrough2112.output

theorem agrees : HardAgrees 2176 output :=
  packedHardScan_sound (first:=2112) (length:=64) OrdinaryThrough2112.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough2176

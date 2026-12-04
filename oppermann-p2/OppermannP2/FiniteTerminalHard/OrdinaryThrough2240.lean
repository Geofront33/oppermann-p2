import OppermannP2.FiniteTerminalHard.OrdinaryThrough2176

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough2240

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 2176, 64, 8 from OrdinaryThrough2176.output

theorem agrees : HardAgrees 2240 output :=
  packedHardScan_sound (first:=2176) (length:=64) OrdinaryThrough2176.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough2240

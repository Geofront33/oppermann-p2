import OppermannP2.FiniteTerminalHard.OrdinaryThrough2304

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough2336

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 2304, 32, 8 from OrdinaryThrough2304.output

theorem agrees : HardAgrees 2336 output :=
  packedHardScan_sound (first:=2304) (length:=32) OrdinaryThrough2304.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough2336

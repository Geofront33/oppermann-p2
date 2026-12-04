import OppermannP2.FiniteTerminalHard.OrdinaryThrough2240

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough2304

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 2240, 64, 8 from OrdinaryThrough2240.output

theorem agrees : HardAgrees 2304 output :=
  packedHardScan_sound (first:=2240) (length:=64) OrdinaryThrough2240.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough2304

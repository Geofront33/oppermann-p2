import OppermannP2.FiniteTerminalHard.OrdinaryThrough1984

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough2048

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 1984, 64, 8 from OrdinaryThrough1984.output

theorem agrees : HardAgrees 2048 output :=
  packedHardScan_sound (first:=1984) (length:=64) OrdinaryThrough1984.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough2048

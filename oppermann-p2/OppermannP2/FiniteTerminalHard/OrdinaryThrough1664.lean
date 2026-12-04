import OppermannP2.FiniteTerminalHard.OrdinaryThrough1600

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1664

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 1600, 64, 8 from OrdinaryThrough1600.output

theorem agrees : HardAgrees 1664 output :=
  packedHardScan_sound (first:=1600) (length:=64) OrdinaryThrough1600.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1664

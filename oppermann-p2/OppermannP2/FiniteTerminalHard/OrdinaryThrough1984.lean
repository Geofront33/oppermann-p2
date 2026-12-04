import OppermannP2.FiniteTerminalHard.OrdinaryThrough1920

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1984

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 1920, 64, 8 from OrdinaryThrough1920.output

theorem agrees : HardAgrees 1984 output :=
  packedHardScan_sound (first:=1920) (length:=64) OrdinaryThrough1920.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1984

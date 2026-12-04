import OppermannP2.FiniteTerminalHard.OrdinaryThrough1216

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1280

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 1216, 64, 8 from OrdinaryThrough1216.output

theorem agrees : HardAgrees 1280 output :=
  packedHardScan_sound (first:=1216) (length:=64) OrdinaryThrough1216.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1280

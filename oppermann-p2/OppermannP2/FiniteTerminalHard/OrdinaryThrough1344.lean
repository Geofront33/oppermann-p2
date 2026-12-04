import OppermannP2.FiniteTerminalHard.OrdinaryThrough1280

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1344

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 1280, 64, 8 from OrdinaryThrough1280.output

theorem agrees : HardAgrees 1344 output :=
  packedHardScan_sound (first:=1280) (length:=64) OrdinaryThrough1280.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1344

import OppermannP2.FiniteTerminalHard.OrdinaryThrough1856

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1920

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 1856, 64, 8 from OrdinaryThrough1856.output

theorem agrees : HardAgrees 1920 output :=
  packedHardScan_sound (first:=1856) (length:=64) OrdinaryThrough1856.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1920

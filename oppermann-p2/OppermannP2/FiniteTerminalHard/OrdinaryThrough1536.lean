import OppermannP2.FiniteTerminalHard.OrdinaryThrough1472

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1536

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 1472, 64, 8 from OrdinaryThrough1472.output

theorem agrees : HardAgrees 1536 output :=
  packedHardScan_sound (first:=1472) (length:=64) OrdinaryThrough1472.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1536

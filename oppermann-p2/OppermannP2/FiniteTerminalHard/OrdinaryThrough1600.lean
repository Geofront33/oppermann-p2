import OppermannP2.FiniteTerminalHard.OrdinaryThrough1536

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1600

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 1536, 64, 8 from OrdinaryThrough1536.output

theorem agrees : HardAgrees 1600 output :=
  packedHardScan_sound (first:=1536) (length:=64) OrdinaryThrough1536.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1600

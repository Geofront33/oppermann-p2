import OppermannP2.FiniteTerminalHard.OrdinaryThrough1792

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1856

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 1792, 64, 8 from OrdinaryThrough1792.output

theorem agrees : HardAgrees 1856 output :=
  packedHardScan_sound (first:=1792) (length:=64) OrdinaryThrough1792.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1856

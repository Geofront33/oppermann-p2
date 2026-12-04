import OppermannP2.FiniteTerminalHard.OrdinaryThrough1728

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1792

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 1728, 64, 8 from OrdinaryThrough1728.output

theorem agrees : HardAgrees 1792 output :=
  packedHardScan_sound (first:=1728) (length:=64) OrdinaryThrough1728.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1792

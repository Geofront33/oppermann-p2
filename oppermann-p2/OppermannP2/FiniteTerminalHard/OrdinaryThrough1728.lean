import OppermannP2.FiniteTerminalHard.OrdinaryThrough1664

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1728

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

ordinaryHardReplay% 1664, 64, 8 from OrdinaryThrough1664.output

theorem agrees : HardAgrees 1728 output :=
  packedHardScan_sound (first:=1664) (length:=64) OrdinaryThrough1664.agrees checked

#print axioms agrees

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial.OrdinaryThrough1728

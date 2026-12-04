import OppermannP2.HalfGreavesSixthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (0, 0) = (150625169063, 1620901929) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 128 (0,0) = (150625169063, 1620901929) :=
  high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (150625169063, 1620901929) = (159883916312, 4330932857) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 256 (0,0) = (159883916312, 4330932857) :=
  @joinHigh rowCost 4608 128 128 (0,0) (150625169063, 1620901929) (159883916312, 4330932857) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (159883916312, 4330932857) = (175618904081, 7267354680) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 384 (0,0) = (175618904081, 7267354680) :=
  @joinHigh rowCost 4480 128 256 (0,0) (159883916312, 4330932857) (175618904081, 7267354680) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (175618904081, 7267354680) = (205141185064, 10608180153) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 512 (0,0) = (205141185064, 10608180153) :=
  @joinHigh rowCost 4352 128 384 (0,0) (175618904081, 7267354680) (205141185064, 10608180153) throughHigh4480 high4352

end OppermannP2.HalfGreaves.Reduced.Sixth

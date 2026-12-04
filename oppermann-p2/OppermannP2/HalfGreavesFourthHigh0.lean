import OppermannP2.HalfGreavesFourthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (0, 0) = (155819140410, 1735251841) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 128 (0,0) = (155819140410, 1735251841) :=
  high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (155819140410, 1735251841) = (165397154805, 4637988200) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 256 (0,0) = (165397154805, 4637988200) :=
  @joinHigh rowCost 4352 128 128 (0,0) (155819140410, 1735251841) (165397154805, 4637988200) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (165397154805, 4637988200) = (181674728360, 7785160608) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 384 (0,0) = (181674728360, 7785160608) :=
  @joinHigh rowCost 4224 128 256 (0,0) (165397154805, 4637988200) (181674728360, 7785160608) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (181674728360, 7785160608) = (212215019032, 11368060484) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 512 (0,0) = (212215019032, 11368060484) :=
  @joinHigh rowCost 4096 128 384 (0,0) (181674728360, 7785160608) (212215019032, 11368060484) throughHigh4224 high4096

end OppermannP2.HalfGreaves.Reduced.Fourth

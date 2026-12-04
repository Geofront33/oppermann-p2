import OppermannP2.HalfGreavesInitial40Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial40

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (0, 0) = (225937753594, 3666536895) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 128 (0,0) = (225937753594, 3666536895) :=
  high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (225937753594, 3666536895) = (239825874467, 9843890609) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 256 (0,0) = (239825874467, 9843890609) :=
  @joinHigh rowCost 2048 128 128 (0,0) (225937753594, 3666536895) (239825874467, 9843890609) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (239825874467, 9843890609) = (263428356121, 16598620492) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 384 (0,0) = (263428356121, 16598620492) :=
  @joinHigh rowCost 1920 128 256 (0,0) (239825874467, 9843890609) (263428356121, 16598620492) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (263428356121, 16598620492) = (307711777596, 24357315117) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 512 (0,0) = (307711777596, 24357315117) :=
  @joinHigh rowCost 1792 128 384 (0,0) (263428356121, 16598620492) (307711777596, 24357315117) throughHigh1920 high1792

end OppermannP2.HalfGreaves.Reduced.Initial40

import OppermannP2.HalfGreavesThirteenthHigh7

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (320785605508, 174084332025) = (322525925670, 183409396761) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 4224 (0,0) = (322525925670, 183409396761) :=
  @joinHigh rowCost 1536 128 4096 (0,0) (320785605508, 174084332025) (322525925670, 183409396761) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (322525925670, 183409396761) = (324938332899, 193072181901) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 4352 (0,0) = (324938332899, 193072181901) :=
  @joinHigh rowCost 1408 128 4224 (0,0) (322525925670, 183409396761) (324938332899, 193072181901) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (324938332899, 193072181901) = (327063277105, 203109593240) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 4480 (0,0) = (327063277105, 203109593240) :=
  @joinHigh rowCost 1280 128 4352 (0,0) (324938332899, 193072181901) (327063277105, 203109593240) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (327063277105, 203109593240) = (329056159526, 213523002371) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 4608 (0,0) = (329056159526, 213523002371) :=
  @joinHigh rowCost 1152 128 4480 (0,0) (327063277105, 203109593240) (329056159526, 213523002371) throughHigh1280 high1152

end OppermannP2.HalfGreaves.Reduced.Thirteenth

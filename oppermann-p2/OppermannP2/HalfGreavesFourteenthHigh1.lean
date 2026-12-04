import OppermannP2.HalfGreavesFourteenthHigh0

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (181006927998, 8220363990) = (194192103061, 11239605173) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 640 (0,0) = (194192103061, 11239605173) :=
  @joinHigh rowCost 5248 128 512 (0,0) (181006927998, 8220363990) (194192103061, 11239605173) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (194192103061, 11239605173) = (209669087135, 14467388539) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 768 (0,0) = (209669087135, 14467388539) :=
  @joinHigh rowCost 5120 128 640 (0,0) (194192103061, 11239605173) (209669087135, 14467388539) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (209669087135, 14467388539) = (217184572984, 17912904539) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 896 (0,0) = (217184572984, 17912904539) :=
  @joinHigh rowCost 4992 128 768 (0,0) (209669087135, 14467388539) (217184572984, 17912904539) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (217184572984, 17912904539) = (227537564093, 21595232509) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 1024 (0,0) = (227537564093, 21595232509) :=
  @joinHigh rowCost 4864 128 896 (0,0) (217184572984, 17912904539) (227537564093, 21595232509) throughHigh4992 high4864

end OppermannP2.HalfGreaves.Reduced.Fourteenth

import OppermannP2.HalfGreavesSecondLow4

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem low1280 : lowPart secondCost 1152 1280 64 = 10905172731 := by decide +kernel
theorem throughLow1344 : lowPart secondCost 1152 0 1344 = 392632918089 :=
  @joinLow secondCost 1152 0 1280 64 381727745358 10905172731 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart secondCost 1152 1344 64 = 10547164379 := by decide +kernel
theorem throughLow1408 : lowPart secondCost 1152 0 1408 = 403180082468 :=
  @joinLow secondCost 1152 0 1344 64 392632918089 10547164379 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart secondCost 1152 1408 64 = 10217749600 := by decide +kernel
theorem throughLow1472 : lowPart secondCost 1152 0 1472 = 413397832068 :=
  @joinLow secondCost 1152 0 1408 64 403180082468 10217749600 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart secondCost 1152 1472 64 = 9885613133 := by decide +kernel
theorem throughLow1536 : lowPart secondCost 1152 0 1536 = 423283445201 :=
  @joinLow secondCost 1152 0 1472 64 413397832068 9885613133 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Second

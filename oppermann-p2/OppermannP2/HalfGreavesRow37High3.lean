import OppermannP2.HalfGreavesRow37High2

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (189687389750, 20762413282) = (194163561053, 23209262154) := by decide +kernel

theorem throughHigh7168 : highAcc rowCost 7168 1664 (0,0) = (194163561053, 23209262154) :=
  @joinHigh rowCost 7168 128 1536 (0,0) (189687389750, 20762413282) (194163561053, 23209262154) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (194163561053, 23209262154) = (198484912164, 25745498942) := by decide +kernel

theorem throughHigh7040 : highAcc rowCost 7040 1792 (0,0) = (198484912164, 25745498942) :=
  @joinHigh rowCost 7040 128 1664 (0,0) (194163561053, 23209262154) (198484912164, 25745498942) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (198484912164, 25745498942) = (202136214374, 28365515489) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 1920 (0,0) = (202136214374, 28365515489) :=
  @joinHigh rowCost 6912 128 1792 (0,0) (198484912164, 25745498942) (202136214374, 28365515489) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (202136214374, 28365515489) = (205526749711, 31067843435) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 2048 (0,0) = (205526749711, 31067843435) :=
  @joinHigh rowCost 6784 128 1920 (0,0) (202136214374, 28365515489) (205526749711, 31067843435) throughHigh6912 high6784

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

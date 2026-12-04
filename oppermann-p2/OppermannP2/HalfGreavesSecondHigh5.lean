import OppermannP2.HalfGreavesSecondHigh4

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc secondCost 1664 128 (351277777039, 124598205264) = (354722951196, 134543690901) := by decide +kernel
theorem throughHigh1664 : highAcc secondCost 1664 2688 (0,0) = (354722951196, 134543690901) :=
  @joinHigh secondCost 1664 128 2560 (0,0) (351277777039, 124598205264) (354722951196, 134543690901) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc secondCost 1536 128 (354722951196, 134543690901) = (357888738773, 144873428480) := by decide +kernel
theorem throughHigh1536 : highAcc secondCost 1536 2816 (0,0) = (357888738773, 144873428480) :=
  @joinHigh secondCost 1536 128 2688 (0,0) (354722951196, 134543690901) (357888738773, 144873428480) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc secondCost 1408 128 (357888738773, 144873428480) = (362232370160, 155617024626) := by decide +kernel
theorem throughHigh1408 : highAcc secondCost 1408 2944 (0,0) = (362232370160, 155617024626) :=
  @joinHigh secondCost 1408 128 2816 (0,0) (357888738773, 144873428480) (362232370160, 155617024626) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc secondCost 1280 128 (362232370160, 155617024626) = (366658003491, 166844545995) := by decide +kernel
theorem throughHigh1280 : highAcc secondCost 1280 3072 (0,0) = (366658003491, 166844545995) :=
  @joinHigh secondCost 1280 128 2944 (0,0) (362232370160, 155617024626) (366658003491, 166844545995) throughHigh1408 high1280

end OppermannP2.HalfGreaves.Reduced.Second

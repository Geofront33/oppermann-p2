import OppermannP2.HalfGreavesInitial53High6

namespace OppermannP2.HalfGreaves.Reduced.Initial53

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (404781475701, 249201683268) = (407806937450, 265789619092) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 3712 (0,0) = (407806937450, 265789619092) :=
  @joinHigh rowCost 256 128 3584 (0,0) (404781475701, 249201683268) (407806937450, 265789619092) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (407806937450, 265789619092) = (411975009780, 283230069584) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 3840 (0,0) = (411975009780, 283230069584) :=
  @joinHigh rowCost 128 128 3712 (0,0) (407806937450, 265789619092) (411975009780, 283230069584) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (411975009780, 283230069584) = (415394106237, 301619883485) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 3968 (0,0) = (415394106237, 301619883485) :=
  @joinHigh rowCost 0 128 3840 (0,0) (411975009780, 283230069584) (415394106237, 301619883485) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial53

import OppermannP2.HalfGreavesInitial46High4

namespace OppermannP2.HalfGreaves.Reduced.Initial46

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (427642511178, 197346376013) = (431836636238, 214203907206) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 2688 (0,0) = (431836636238, 214203907206) :=
  @joinHigh rowCost 384 128 2560 (0,0) (427642511178, 197346376013) (431836636238, 214203907206) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (431836636238, 214203907206) = (435690638506, 231914222004) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 2816 (0,0) = (435690638506, 231914222004) :=
  @joinHigh rowCost 256 128 2688 (0,0) (431836636238, 214203907206) (435690638506, 231914222004) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (435690638506, 231914222004) = (440978537586, 250561577395) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 2944 (0,0) = (440978537586, 250561577395) :=
  @joinHigh rowCost 128 128 2816 (0,0) (435690638506, 231914222004) (440978537586, 250561577395) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (440978537586, 250561577395) = (446366265119, 270307686965) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 3072 (0,0) = (446366265119, 270307686965) :=
  @joinHigh rowCost 0 128 2944 (0,0) (440978537586, 250561577395) (446366265119, 270307686965) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial46

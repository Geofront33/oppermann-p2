import OppermannP2.HalfGreavesFifthHigh4

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (333416195156, 110623191543) = (336686190965, 119327230565) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 2688 (0,0) = (336686190965, 119327230565) :=
  @joinHigh rowCost 2048 128 2560 (0,0) (333416195156, 110623191543) (336686190965, 119327230565) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (336686190965, 119327230565) = (339691006293, 128347173265) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 2816 (0,0) = (339691006293, 128347173265) :=
  @joinHigh rowCost 1920 128 2688 (0,0) (336686190965, 119327230565) (339691006293, 128347173265) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (339691006293, 128347173265) = (343813775067, 137706127177) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 2944 (0,0) = (343813775067, 137706127177) :=
  @joinHigh rowCost 1792 128 2816 (0,0) (339691006293, 128347173265) (343813775067, 137706127177) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (343813775067, 137706127177) = (347994723838, 147461402058) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 3072 (0,0) = (347994723838, 147461402058) :=
  @joinHigh rowCost 1664 128 2944 (0,0) (343813775067, 137706127177) (347994723838, 147461402058) throughHigh1792 high1664

end OppermannP2.HalfGreaves.Reduced.Fifth

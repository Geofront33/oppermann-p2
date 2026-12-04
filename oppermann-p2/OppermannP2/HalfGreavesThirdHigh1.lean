import OppermannP2.HalfGreavesThirdHigh0

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (215938089541, 11778999079) = (231667772072, 16135752693) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 640 (0,0) = (231667772072, 16135752693) :=
  @joinHigh rowCost 3840 128 512 (0,0) (215938089541, 11778999079) (231667772072, 16135752693) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (231667772072, 16135752693) = (250131542546, 20809151662) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 768 (0,0) = (250131542546, 20809151662) :=
  @joinHigh rowCost 3712 128 640 (0,0) (231667772072, 16135752693) (250131542546, 20809151662) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (250131542546, 20809151662) = (259097385315, 25815111207) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 896 (0,0) = (259097385315, 25815111207) :=
  @joinHigh rowCost 3584 128 768 (0,0) (250131542546, 20809151662) (259097385315, 25815111207) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (259097385315, 25815111207) = (271448322076, 31184475549) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 1024 (0,0) = (271448322076, 31184475549) :=
  @joinHigh rowCost 3456 128 896 (0,0) (259097385315, 25815111207) (271448322076, 31184475549) throughHigh3584 high3456

end OppermannP2.HalfGreaves.Reduced.Third

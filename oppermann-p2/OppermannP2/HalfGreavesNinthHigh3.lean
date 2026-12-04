import OppermannP2.HalfGreavesNinthHigh2

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (273992896305, 44869327211) = (280458477076, 50358777980) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 1664 (0,0) = (280458477076, 50358777980) :=
  @joinHigh rowCost 3584 128 1536 (0,0) (273992896305, 44869327211) (280458477076, 50358777980) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (280458477076, 50358777980) = (286700428681, 56090070048) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 1792 (0,0) = (286700428681, 56090070048) :=
  @joinHigh rowCost 3456 128 1664 (0,0) (280458477076, 50358777980) (286700428681, 56090070048) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (286700428681, 56090070048) = (291974531874, 62055559669) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 1920 (0,0) = (291974531874, 62055559669) :=
  @joinHigh rowCost 3328 128 1792 (0,0) (286700428681, 56090070048) (291974531874, 62055559669) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (291974531874, 62055559669) = (296871971805, 68256282589) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 2048 (0,0) = (296871971805, 68256282589) :=
  @joinHigh rowCost 3200 128 1920 (0,0) (291974531874, 62055559669) (296871971805, 68256282589) throughHigh3328 high3200

end OppermannP2.HalfGreaves.Reduced.Ninth

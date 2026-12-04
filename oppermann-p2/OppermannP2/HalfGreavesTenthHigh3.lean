import OppermannP2.HalfGreavesTenthHigh2

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (269711757300, 43390754427) = (276076313372, 48689488223) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 1664 (0,0) = (276076313372, 48689488223) :=
  @joinHigh rowCost 3712 128 1536 (0,0) (269711757300, 43390754427) (276076313372, 48689488223) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (276076313372, 48689488223) = (282220734483, 54219491150) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 1792 (0,0) = (282220734483, 54219491150) :=
  @joinHigh rowCost 3584 128 1664 (0,0) (276076313372, 48689488223) (282220734483, 54219491150) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (282220734483, 54219491150) = (287412429813, 59973116903) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 1920 (0,0) = (287412429813, 59973116903) :=
  @joinHigh rowCost 3456 128 1792 (0,0) (282220734483, 54219491150) (287412429813, 59973116903) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (287412429813, 59973116903) = (292233347245, 65951078511) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 2048 (0,0) = (292233347245, 65951078511) :=
  @joinHigh rowCost 3328 128 1920 (0,0) (287412429813, 59973116903) (292233347245, 65951078511) throughHigh3456 high3328

end OppermannP2.HalfGreaves.Reduced.Tenth

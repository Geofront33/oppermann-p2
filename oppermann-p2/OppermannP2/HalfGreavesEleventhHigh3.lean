import OppermannP2.HalfGreavesEleventhHigh2

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (265562345649, 41984241192) = (271828985474, 47102063402) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 1664 (0,0) = (271828985474, 47102063402) :=
  @joinHigh rowCost 3840 128 1536 (0,0) (265562345649, 41984241192) (271828985474, 47102063402) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (271828985474, 47102063402) = (277878877030, 52441244137) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 1792 (0,0) = (277878877030, 52441244137) :=
  @joinHigh rowCost 3712 128 1664 (0,0) (271828985474, 47102063402) (277878877030, 52441244137) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (277878877030, 52441244137) = (282990700124, 57994152707) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 1920 (0,0) = (282990700124, 57994152707) :=
  @joinHigh rowCost 3584 128 1792 (0,0) (277878877030, 52441244137) (282990700124, 57994152707) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (282990700124, 57994152707) = (287737449595, 63761215868) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 2048 (0,0) = (287737449595, 63761215868) :=
  @joinHigh rowCost 3456 128 1920 (0,0) (282990700124, 57994152707) (287737449595, 63761215868) throughHigh3584 high3456

end OppermannP2.HalfGreaves.Reduced.Eleventh

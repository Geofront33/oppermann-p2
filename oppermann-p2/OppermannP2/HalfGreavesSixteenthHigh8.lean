import OppermannP2.HalfGreavesSixteenthHigh7

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (307037650987, 156459801571) = (308694345684, 164671179159) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 4224 (0,0) = (308694345684, 164671179159) :=
  @joinHigh rowCost 1920 128 4096 (0,0) (307037650987, 156459801571) (308694345684, 164671179159) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (308694345684, 164671179159) = (311050226758, 173160107092) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 4352 (0,0) = (311050226758, 173160107092) :=
  @joinHigh rowCost 1792 128 4224 (0,0) (308694345684, 164671179159) (311050226758, 173160107092) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (311050226758, 173160107092) = (313024184142, 181954686254) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 4480 (0,0) = (313024184142, 181954686254) :=
  @joinHigh rowCost 1664 128 4352 (0,0) (311050226758, 173160107092) (313024184142, 181954686254) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (313024184142, 181954686254) = (315023511451, 191056130253) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 4608 (0,0) = (315023511451, 191056130253) :=
  @joinHigh rowCost 1536 128 4480 (0,0) (313024184142, 181954686254) (315023511451, 191056130253) throughHigh1664 high1536

end OppermannP2.HalfGreaves.Reduced.Sixteenth

import OppermannP2.HalfGreavesNinthHigh5

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (323308892112, 126458082757) = (325712147435, 134888195941) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 3200 (0,0) = (325712147435, 134888195941) :=
  @joinHigh rowCost 2048 128 3072 (0,0) (323308892112, 126458082757) (325712147435, 134888195941) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (325712147435, 134888195941) = (328005577243, 143605733303) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 3328 (0,0) = (328005577243, 143605733303) :=
  @joinHigh rowCost 1920 128 3200 (0,0) (325712147435, 134888195941) (328005577243, 143605733303) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (328005577243, 143605733303) = (330197195001, 152623800688) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 3456 (0,0) = (330197195001, 152623800688) :=
  @joinHigh rowCost 1792 128 3328 (0,0) (328005577243, 143605733303) (330197195001, 152623800688) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (330197195001, 152623800688) = (332290278193, 161956132852) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 3584 (0,0) = (332290278193, 161956132852) :=
  @joinHigh rowCost 1664 128 3456 (0,0) (330197195001, 152623800688) (332290278193, 161956132852) throughHigh1792 high1664

end OppermannP2.HalfGreaves.Reduced.Ninth

import OppermannP2.HalfGreavesFifteenthHigh2

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (250167427061, 36991698481) = (256070783418, 41471462279) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 1664 (0,0) = (256070783418, 41471462279) :=
  @joinHigh rowCost 4352 128 1536 (0,0) (250167427061, 36991698481) (256070783418, 41471462279) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (256070783418, 41471462279) = (261769956622, 46138569188) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 1792 (0,0) = (261769956622, 46138569188) :=
  @joinHigh rowCost 4224 128 1664 (0,0) (256070783418, 41471462279) (261769956622, 46138569188) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (261769956622, 46138569188) = (266585442145, 50985582617) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 1920 (0,0) = (266585442145, 50985582617) :=
  @joinHigh rowCost 4096 128 1792 (0,0) (261769956622, 46138569188) (266585442145, 50985582617) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (266585442145, 50985582617) = (271057017735, 56012072331) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 2048 (0,0) = (271057017735, 56012072331) :=
  @joinHigh rowCost 3968 128 1920 (0,0) (266585442145, 50985582617) (271057017735, 56012072331) throughHigh4096 high3968

end OppermannP2.HalfGreaves.Reduced.Fifteenth

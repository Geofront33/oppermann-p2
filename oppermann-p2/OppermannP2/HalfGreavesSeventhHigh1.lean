import OppermannP2.HalfGreavesSeventhHigh0

namespace OppermannP2.HalfGreaves.Reduced.Seventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (201778214817, 10256504669) = (216476442756, 14039292224) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 640 (0,0) = (216476442756, 14039292224) :=
  @joinHigh rowCost 4352 128 512 (0,0) (201778214817, 10256504669) (216476442756, 14039292224) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (216476442756, 14039292224) = (233729474183, 18091420299) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 768 (0,0) = (233729474183, 18091420299) :=
  @joinHigh rowCost 4224 128 640 (0,0) (216476442756, 14039292224) (233729474183, 18091420299) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (233729474183, 18091420299) = (242107392835, 22425739136) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 896 (0,0) = (242107392835, 22425739136) :=
  @joinHigh rowCost 4096 128 768 (0,0) (233729474183, 18091420299) (242107392835, 22425739136) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (242107392835, 22425739136) = (253648432104, 27067818301) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 1024 (0,0) = (253648432104, 27067818301) :=
  @joinHigh rowCost 3968 128 896 (0,0) (242107392835, 22425739136) (253648432104, 27067818301) throughHigh4096 high3968

end OppermannP2.HalfGreaves.Reduced.Seventh

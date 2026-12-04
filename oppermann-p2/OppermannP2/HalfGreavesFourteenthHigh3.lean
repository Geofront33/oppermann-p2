import OppermannP2.HalfGreavesFourteenthHigh2

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (253846359812, 38152670365) = (259836530233, 42780229493) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 1664 (0,0) = (259836530233, 42780229493) :=
  @joinHigh rowCost 4224 128 1536 (0,0) (253846359812, 38152670365) (259836530233, 42780229493) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (259836530233, 42780229493) = (265619514808, 47602878639) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 1792 (0,0) = (265619514808, 47602878639) :=
  @joinHigh rowCost 4096 128 1664 (0,0) (259836530233, 42780229493) (265619514808, 47602878639) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (265619514808, 47602878639) = (270505816295, 52613117042) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 1920 (0,0) = (270505816295, 52613117042) :=
  @joinHigh rowCost 3968 128 1792 (0,0) (265619514808, 47602878639) (270505816295, 52613117042) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (270505816295, 52613117042) = (275043150348, 57810691954) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 2048 (0,0) = (275043150348, 57810691954) :=
  @joinHigh rowCost 3840 128 1920 (0,0) (270505816295, 52613117042) (275043150348, 57810691954) throughHigh3968 high3840

end OppermannP2.HalfGreaves.Reduced.Fourteenth

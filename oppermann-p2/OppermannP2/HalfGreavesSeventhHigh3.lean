import OppermannP2.HalfGreavesSeventhHigh2

namespace OppermannP2.HalfGreaves.Reduced.Seventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (282976269954, 48063182265) = (289653836981, 53966450342) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 1664 (0,0) = (289653836981, 53966450342) :=
  @joinHigh rowCost 3328 128 1536 (0,0) (282976269954, 48063182265) (289653836981, 53966450342) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (289653836981, 53966450342) = (296100442736, 60134931405) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 1792 (0,0) = (296100442736, 60134931405) :=
  @joinHigh rowCost 3200 128 1664 (0,0) (289653836981, 53966450342) (296100442736, 60134931405) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (296100442736, 60134931405) = (301547467345, 66561054532) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 1920 (0,0) = (301547467345, 66561054532) :=
  @joinHigh rowCost 3072 128 1792 (0,0) (296100442736, 60134931405) (301547467345, 66561054532) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (301547467345, 66561054532) = (306605479077, 73246630347) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 2048 (0,0) = (306605479077, 73246630347) :=
  @joinHigh rowCost 2944 128 1920 (0,0) (301547467345, 66561054532) (306605479077, 73246630347) throughHigh3072 high2944

end OppermannP2.HalfGreaves.Reduced.Seventh

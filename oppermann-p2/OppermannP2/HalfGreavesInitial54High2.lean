import OppermannP2.HalfGreavesInitial54High1

namespace OppermannP2.HalfGreaves.Reduced.Initial54

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (286528784413, 34922094784) = (294011347680, 41288895059) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 1152 (0,0) = (294011347680, 41288895059) :=
  @joinHigh rowCost 2944 128 1024 (0,0) (286528784413, 34922094784) (294011347680, 41288895059) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (294011347680, 41288895059) = (301301387510, 47970931001) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 1280 (0,0) = (301301387510, 47970931001) :=
  @joinHigh rowCost 2816 128 1152 (0,0) (294011347680, 41288895059) (301301387510, 47970931001) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (301301387510, 47970931001) = (311064667807, 55003910060) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 1408 (0,0) = (311064667807, 55003910060) :=
  @joinHigh rowCost 2688 128 1280 (0,0) (301301387510, 47970931001) (311064667807, 55003910060) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (311064667807, 55003910060) = (319658379022, 62420661241) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 1536 (0,0) = (319658379022, 62420661241) :=
  @joinHigh rowCost 2560 128 1408 (0,0) (311064667807, 55003910060) (319658379022, 62420661241) throughHigh2688 high2560

end OppermannP2.HalfGreaves.Reduced.Initial54

import OppermannP2.HalfGreavesInitial51High1

namespace OppermannP2.HalfGreaves.Reduced.Initial51

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (303383418791, 39375458058) = (311306132838, 46592750299) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 1152 (0,0) = (311306132838, 46592750299) :=
  @joinHigh rowCost 2560 128 1024 (0,0) (303383418791, 39375458058) (311306132838, 46592750299) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (311306132838, 46592750299) = (319024998540, 54179418399) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 1280 (0,0) = (319024998540, 54179418399) :=
  @joinHigh rowCost 2432 128 1152 (0,0) (311306132838, 46592750299) (319024998540, 54179418399) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (319024998540, 54179418399) = (329362589442, 62177854256) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 1408 (0,0) = (329362589442, 62177854256) :=
  @joinHigh rowCost 2304 128 1280 (0,0) (319024998540, 54179418399) (329362589442, 62177854256) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (329362589442, 62177854256) = (338461813082, 70627474390) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 1536 (0,0) = (338461813082, 70627474390) :=
  @joinHigh rowCost 2176 128 1408 (0,0) (329362589442, 62177854256) (338461813082, 70627474390) throughHigh2304 high2176

end OppermannP2.HalfGreaves.Reduced.Initial51

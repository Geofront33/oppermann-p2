import OppermannP2.HalfGreavesEighthHigh6

namespace OppermannP2.HalfGreaves.Reduced.Eighth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (337649798809, 168319208943) = (339678564192, 178430468558) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 3712 (0,0) = (339678564192, 178430468558) :=
  @joinHigh rowCost 1408 128 3584 (0,0) (337649798809, 168319208943) (339678564192, 178430468558) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (339678564192, 178430468558) = (341618372944, 188913958068) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 3840 (0,0) = (341618372944, 188913958068) :=
  @joinHigh rowCost 1280 128 3712 (0,0) (339678564192, 178430468558) (341618372944, 188913958068) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (341618372944, 188913958068) = (343641895416, 199791398316) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 3968 (0,0) = (343641895416, 199791398316) :=
  @joinHigh rowCost 1152 128 3840 (0,0) (341618372944, 188913958068) (343641895416, 199791398316) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (343641895416, 199791398316) = (346655412404, 211106947853) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 4096 (0,0) = (346655412404, 211106947853) :=
  @joinHigh rowCost 1024 128 3968 (0,0) (343641895416, 199791398316) (346655412404, 211106947853) throughHigh1152 high1024

end OppermannP2.HalfGreaves.Reduced.Eighth

import OppermannP2.HalfGreavesInitial54High6

namespace OppermannP2.HalfGreaves.Reduced.Initial54

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (397027466105, 237645837469) = (400456545483, 253293147812) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 3712 (0,0) = (400456545483, 253293147812) :=
  @joinHigh rowCost 384 128 3584 (0,0) (397027466105, 237645837469) (400456545483, 253293147812) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (400456545483, 253293147812) = (404014976597, 269702246463) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 3840 (0,0) = (404014976597, 269702246463) :=
  @joinHigh rowCost 256 128 3712 (0,0) (400456545483, 253293147812) (404014976597, 269702246463) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (404014976597, 269702246463) = (407940331254, 286993097390) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 3968 (0,0) = (407940331254, 286993097390) :=
  @joinHigh rowCost 128 128 3840 (0,0) (404014976597, 269702246463) (407940331254, 286993097390) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (407940331254, 286993097390) = (410683822298, 305175266855) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 4096 (0,0) = (410683822298, 305175266855) :=
  @joinHigh rowCost 0 128 3968 (0,0) (407940331254, 286993097390) (410683822298, 305175266855) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial54

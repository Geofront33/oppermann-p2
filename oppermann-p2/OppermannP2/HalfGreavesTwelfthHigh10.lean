import OppermannP2.HalfGreavesTwelfthHigh9

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (342286471571, 270366099755) = (344084068452, 283821354765) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 5248 (0,0) = (344084068452, 283821354765) :=
  @joinHigh rowCost 384 128 5120 (0,0) (342286471571, 270366099755) (344084068452, 283821354765) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (344084068452, 283821354765) = (346734056136, 297921473358) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 5376 (0,0) = (346734056136, 297921473358) :=
  @joinHigh rowCost 256 128 5248 (0,0) (344084068452, 283821354765) (346734056136, 297921473358) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (346734056136, 297921473358) = (349363318915, 312726850096) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 5504 (0,0) = (349363318915, 312726850096) :=
  @joinHigh rowCost 128 128 5376 (0,0) (346734056136, 297921473358) (349363318915, 312726850096) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (349363318915, 312726850096) = (352896186986, 328336139092) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 5632 (0,0) = (352896186986, 328336139092) :=
  @joinHigh rowCost 0 128 5504 (0,0) (349363318915, 312726850096) (352896186986, 328336139092) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Twelfth

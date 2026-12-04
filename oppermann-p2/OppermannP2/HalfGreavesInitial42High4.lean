import OppermannP2.HalfGreavesInitial42High3

namespace OppermannP2.HalfGreaves.Reduced.Initial42

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (445307957707, 169529332937) = (451888326684, 187126718652) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 2176 (0,0) = (451888326684, 187126718652) :=
  @joinHigh rowCost 384 128 2048 (0,0) (445307957707, 169529332937) (451888326684, 187126718652) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (451888326684, 187126718652) = (457883670389, 205700110751) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 2304 (0,0) = (457883670389, 205700110751) :=
  @joinHigh rowCost 256 128 2176 (0,0) (451888326684, 187126718652) (457883670389, 205700110751) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (457883670389, 205700110751) = (463400342323, 225309102588) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 2432 (0,0) = (463400342323, 225309102588) :=
  @joinHigh rowCost 128 128 2304 (0,0) (457883670389, 205700110751) (463400342323, 225309102588) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (463400342323, 225309102588) = (468370369385, 246023053317) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 2560 (0,0) = (468370369385, 246023053317) :=
  @joinHigh rowCost 0 128 2432 (0,0) (463400342323, 225309102588) (468370369385, 246023053317) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial42

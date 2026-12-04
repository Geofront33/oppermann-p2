import OppermannP2.HalfGreavesSixteenthHigh10

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (329950724514, 277684727177) = (331036894055, 290642764019) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 5760 (0,0) = (331036894055, 290642764019) :=
  @joinHigh rowCost 384 128 5632 (0,0) (329950724514, 277684727177) (331036894055, 290642764019) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (331036894055, 290642764019) = (332926010986, 304194919149) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 5888 (0,0) = (332926010986, 304194919149) :=
  @joinHigh rowCost 256 128 5760 (0,0) (331036894055, 290642764019) (332926010986, 304194919149) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (332926010986, 304194919149) = (334669240622, 318393849387) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 6016 (0,0) = (334669240622, 318393849387) :=
  @joinHigh rowCost 128 128 5888 (0,0) (332926010986, 304194919149) (334669240622, 318393849387) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (334669240622, 318393849387) = (337322990036, 333330423487) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 6144 (0,0) = (337322990036, 333330423487) :=
  @joinHigh rowCost 0 128 6016 (0,0) (334669240622, 318393849387) (337322990036, 333330423487) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Sixteenth

import OppermannP2.HalfGreavesFourthHigh7

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (382360800071, 252671659782) = (386352244871, 267745761542) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 4224 (0,0) = (386352244871, 267745761542) :=
  @joinHigh rowCost 384 128 4096 (0,0) (382360800071, 252671659782) (386352244871, 267745761542) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (386352244871, 267745761542) = (388234054208, 283545461337) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 4352 (0,0) = (388234054208, 283545461337) :=
  @joinHigh rowCost 256 128 4224 (0,0) (386352244871, 267745761542) (388234054208, 283545461337) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (388234054208, 283545461337) = (391672535470, 300138929212) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 4480 (0,0) = (391672535470, 300138929212) :=
  @joinHigh rowCost 128 128 4352 (0,0) (388234054208, 283545461337) (391672535470, 300138929212) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (391672535470, 300138929212) = (393791990392, 317591602316) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 4608 (0,0) = (393791990392, 317591602316) :=
  @joinHigh rowCost 0 128 4480 (0,0) (391672535470, 300138929212) (393791990392, 317591602316) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Fourth

import OppermannP2.HalfGreavesSeventhHigh7

namespace OppermannP2.HalfGreaves.Reduced.Seventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (352338288017, 219970047346) = (354249787211, 232369332512) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 4224 (0,0) = (354249787211, 232369332512) :=
  @joinHigh rowCost 768 128 4096 (0,0) (352338288017, 219970047346) (354249787211, 232369332512) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (354249787211, 232369332512) = (356899480397, 245299014242) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 4352 (0,0) = (356899480397, 245299014242) :=
  @joinHigh rowCost 640 128 4224 (0,0) (354249787211, 232369332512) (356899480397, 245299014242) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (356899480397, 245299014242) = (359233435508, 258820825303) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 4480 (0,0) = (359233435508, 258820825303) :=
  @joinHigh rowCost 512 128 4352 (0,0) (356899480397, 245299014242) (359233435508, 258820825303) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (359233435508, 258820825303) = (361422339152, 272950814097) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 4608 (0,0) = (361422339152, 272950814097) :=
  @joinHigh rowCost 384 128 4480 (0,0) (359233435508, 258820825303) (361422339152, 272950814097) throughHigh512 high384

end OppermannP2.HalfGreaves.Reduced.Seventh

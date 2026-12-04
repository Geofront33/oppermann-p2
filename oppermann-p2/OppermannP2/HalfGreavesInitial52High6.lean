import OppermannP2.HalfGreavesInitial52High5

namespace OppermannP2.HalfGreaves.Reduced.Initial52

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (394862465298, 199409128514) = (398943880749, 213840987727) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 3200 (0,0) = (398943880749, 213840987727) :=
  @joinHigh rowCost 640 128 3072 (0,0) (394862465298, 199409128514) (398943880749, 213840987727) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (398943880749, 213840987727) = (404195634619, 228998880844) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 3328 (0,0) = (404195634619, 228998880844) :=
  @joinHigh rowCost 512 128 3200 (0,0) (398943880749, 213840987727) (404195634619, 228998880844) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (404195634619, 228998880844) = (407649713980, 244915405427) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 3456 (0,0) = (407649713980, 244915405427) :=
  @joinHigh rowCost 384 128 3328 (0,0) (404195634619, 228998880844) (407649713980, 244915405427) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (407649713980, 244915405427) = (412297753263, 261641269801) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 3584 (0,0) = (412297753263, 261641269801) :=
  @joinHigh rowCost 256 128 3456 (0,0) (407649713980, 244915405427) (412297753263, 261641269801) throughHigh384 high256

end OppermannP2.HalfGreaves.Reduced.Initial52

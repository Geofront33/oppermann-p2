import OppermannP2.HalfGreavesInitial39High0

namespace OppermannP2.HalfGreaves.Reduced.Initial39

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (315601823175, 25663067256) = (338591359182, 35354065675) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 640 (0,0) = (338591359182, 35354065675) :=
  @joinHigh rowCost 1536 128 512 (0,0) (315601823175, 25663067256) (338591359182, 35354065675) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (338591359182, 35354065675) = (365576869875, 45856182014) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 768 (0,0) = (365576869875, 45856182014) :=
  @joinHigh rowCost 1408 128 640 (0,0) (338591359182, 35354065675) (365576869875, 45856182014) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (365576869875, 45856182014) = (378680793921, 57226135143) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 896 (0,0) = (378680793921, 57226135143) :=
  @joinHigh rowCost 1280 128 768 (0,0) (365576869875, 45856182014) (378680793921, 57226135143) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (378680793921, 57226135143) = (396732163034, 69559596128) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 1024 (0,0) = (396732163034, 69559596128) :=
  @joinHigh rowCost 1152 128 896 (0,0) (378680793921, 57226135143) (396732163034, 69559596128) throughHigh1280 high1152

end OppermannP2.HalfGreaves.Reduced.Initial39

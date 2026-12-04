import OppermannP2.HalfGreavesFourteenthHigh9

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (332219222408, 249459600106) = (333963948791, 261568960692) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 5248 (0,0) = (333963948791, 261568960692) :=
  @joinHigh rowCost 640 128 5120 (0,0) (332219222408, 249459600106) (333963948791, 261568960692) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (333963948791, 261568960692) = (336009337164, 274217146244) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 5376 (0,0) = (336009337164, 274217146244) :=
  @joinHigh rowCost 512 128 5248 (0,0) (333963948791, 261568960692) (336009337164, 274217146244) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (336009337164, 274217146244) = (337412828691, 287418584283) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 5504 (0,0) = (337412828691, 287418584283) :=
  @joinHigh rowCost 384 128 5376 (0,0) (336009337164, 274217146244) (337412828691, 287418584283) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (337412828691, 287418584283) = (339655157588, 301238140318) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 5632 (0,0) = (339655157588, 301238140318) :=
  @joinHigh rowCost 256 128 5504 (0,0) (337412828691, 287418584283) (339655157588, 301238140318) throughHigh384 high256

end OppermannP2.HalfGreaves.Reduced.Fourteenth

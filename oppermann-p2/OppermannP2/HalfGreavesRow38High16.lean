import OppermannP2.HalfGreavesRow38High15

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (272643421358, 276754462125) = (274717109468, 286709956777) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 8320 (0,0) = (274717109468, 286709956777) :=
  @joinHigh rowCost 640 128 8192 (0,0) (272643421358, 276754462125) (274717109468, 286709956777) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (274717109468, 286709956777) = (276887181233, 297121497025) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 8448 (0,0) = (276887181233, 297121497025) :=
  @joinHigh rowCost 512 128 8320 (0,0) (274717109468, 286709956777) (276887181233, 297121497025) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (276887181233, 297121497025) = (279146561984, 308028506509) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 8576 (0,0) = (279146561984, 308028506509) :=
  @joinHigh rowCost 384 128 8448 (0,0) (276887181233, 297121497025) (279146561984, 308028506509) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (279146561984, 308028506509) = (281488669117, 319474960366) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 8704 (0,0) = (281488669117, 319474960366) :=
  @joinHigh rowCost 256 128 8576 (0,0) (279146561984, 308028506509) (281488669117, 319474960366) throughHigh384 high256

end OppermannP2.HalfGreaves.MixedPhysical.Row38

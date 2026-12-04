import OppermannP2.HalfGreavesRow38High16

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (281488669117, 319474960366) = (283907443341, 331510182956) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 8832 (0,0) = (283907443341, 331510182956) :=
  @joinHigh rowCost 128 128 8704 (0,0) (281488669117, 319474960366) (283907443341, 331510182956) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (283907443341, 331510182956) = (289411665900, 344256785816) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 8960 (0,0) = (289411665900, 344256785816) :=
  @joinHigh rowCost 0 128 8832 (0,0) (283907443341, 331510182956) (289411665900, 344256785816) throughHigh128 high0

end OppermannP2.HalfGreaves.MixedPhysical.Row38

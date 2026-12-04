import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1468
import FiveCheckpoint1470
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1470

def initial : PackedState := FiveCheckpoint1468.packed
def ending : PackedState := FiveCheckpoint1470.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1468 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1468.bin"
def caps1469 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1469.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1468 => caps1468.check s
  | 1469 => caps1469.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1468 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1470

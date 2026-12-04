import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1470
import FiveCheckpoint1472
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1472

def initial : PackedState := FiveCheckpoint1470.packed
def ending : PackedState := FiveCheckpoint1472.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1470 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1470.bin"
def caps1471 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1471.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1470 => caps1470.check s
  | 1471 => caps1471.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1470 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1472

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1414
import FiveCheckpoint1416
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1416

def initial : PackedState := FiveCheckpoint1414.packed
def ending : PackedState := FiveCheckpoint1416.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1414 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1414.bin"
def caps1415 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1415.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1414 => caps1414.check s
  | 1415 => caps1415.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1414 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1416

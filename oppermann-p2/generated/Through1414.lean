import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1412
import FiveCheckpoint1414
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1414

def initial : PackedState := FiveCheckpoint1412.packed
def ending : PackedState := FiveCheckpoint1414.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1412 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1412.bin"
def caps1413 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1413.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1412 => caps1412.check s
  | 1413 => caps1413.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1412 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1414

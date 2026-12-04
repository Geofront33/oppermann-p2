import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1454
import FiveCheckpoint1456
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1456

def initial : PackedState := FiveCheckpoint1454.packed
def ending : PackedState := FiveCheckpoint1456.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1454 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1454.bin"
def caps1455 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1455.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1454 => caps1454.check s
  | 1455 => caps1455.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1454 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1456

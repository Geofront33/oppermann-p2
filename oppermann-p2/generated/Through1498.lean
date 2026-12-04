import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1496
import FiveCheckpoint1498
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1498

def initial : PackedState := FiveCheckpoint1496.packed
def ending : PackedState := FiveCheckpoint1498.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1496 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1496.bin"
def caps1497 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1497.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1496 => caps1496.check s
  | 1497 => caps1497.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1496 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1498

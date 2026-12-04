import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1528
import FiveCheckpoint1530
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1530

def initial : PackedState := FiveCheckpoint1528.packed
def ending : PackedState := FiveCheckpoint1530.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1528 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1528.bin"
def caps1529 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1529.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1528 => caps1528.check s
  | 1529 => caps1529.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1528 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1530

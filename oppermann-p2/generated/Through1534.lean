import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1532
import FiveCheckpoint1534
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1534

def initial : PackedState := FiveCheckpoint1532.packed
def ending : PackedState := FiveCheckpoint1534.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1532 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1532.bin"
def caps1533 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1533.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1532 => caps1532.check s
  | 1533 => caps1533.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1532 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1534

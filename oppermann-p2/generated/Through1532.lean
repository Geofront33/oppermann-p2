import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1530
import FiveCheckpoint1532
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1532

def initial : PackedState := FiveCheckpoint1530.packed
def ending : PackedState := FiveCheckpoint1532.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1530 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1530.bin"
def caps1531 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1531.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1530 => caps1530.check s
  | 1531 => caps1531.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1530 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1532

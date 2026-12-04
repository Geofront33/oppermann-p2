import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1638
import FiveCheckpoint1640
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1640

def initial : PackedState := FiveCheckpoint1638.packed
def ending : PackedState := FiveCheckpoint1640.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1638 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1638.bin"
def caps1639 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1639.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1638 => caps1638.check s
  | 1639 => caps1639.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1638 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1640

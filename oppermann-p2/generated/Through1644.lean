import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1642
import FiveCheckpoint1644
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1644

def initial : PackedState := FiveCheckpoint1642.packed
def ending : PackedState := FiveCheckpoint1644.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1642 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1642.bin"
def caps1643 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1643.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1642 => caps1642.check s
  | 1643 => caps1643.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1642 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1644

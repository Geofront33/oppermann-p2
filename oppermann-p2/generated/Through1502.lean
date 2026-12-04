import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1500
import FiveCheckpoint1502
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1502

def initial : PackedState := FiveCheckpoint1500.packed
def ending : PackedState := FiveCheckpoint1502.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1500 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1500.bin"
def caps1501 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1501.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1500 => caps1500.check s
  | 1501 => caps1501.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1500 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1502

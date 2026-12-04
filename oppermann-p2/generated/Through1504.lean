import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1502
import FiveCheckpoint1504
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1504

def initial : PackedState := FiveCheckpoint1502.packed
def ending : PackedState := FiveCheckpoint1504.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1502 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1502.bin"
def caps1503 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1503.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1502 => caps1502.check s
  | 1503 => caps1503.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1502 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1504

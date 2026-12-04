import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1534
import FiveCheckpoint1536
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1536

def initial : PackedState := FiveCheckpoint1534.packed
def ending : PackedState := FiveCheckpoint1536.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1534 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1534.bin"
def caps1535 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1535.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1534 => caps1534.check s
  | 1535 => caps1535.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1534 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1536

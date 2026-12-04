import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1460
import FiveCheckpoint1462
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1462

def initial : PackedState := FiveCheckpoint1460.packed
def ending : PackedState := FiveCheckpoint1462.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1460 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1460.bin"
def caps1461 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1461.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1460 => caps1460.check s
  | 1461 => caps1461.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1460 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1462

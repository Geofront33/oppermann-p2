import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1458
import FiveCheckpoint1460
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1460

def initial : PackedState := FiveCheckpoint1458.packed
def ending : PackedState := FiveCheckpoint1460.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1458 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1458.bin"
def caps1459 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1459.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1458 => caps1458.check s
  | 1459 => caps1459.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1458 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1460

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1498
import FiveCheckpoint1500
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1500

def initial : PackedState := FiveCheckpoint1498.packed
def ending : PackedState := FiveCheckpoint1500.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1498 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1498.bin"
def caps1499 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1499.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1498 => caps1498.check s
  | 1499 => caps1499.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1498 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1500

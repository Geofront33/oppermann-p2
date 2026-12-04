import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2388
import FiveCheckpoint2390
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2390

def initial : PackedState := FiveCheckpoint2388.packed
def ending : PackedState := FiveCheckpoint2390.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2388 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2388.bin"
def caps2389 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2389.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2388 => caps2388.check s
  | 2389 => caps2389.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2388 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2390

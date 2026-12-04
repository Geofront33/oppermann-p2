import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2294
import FiveCheckpoint2296
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2296

def initial : PackedState := FiveCheckpoint2294.packed
def ending : PackedState := FiveCheckpoint2296.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2294 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2294.bin"
def caps2295 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2295.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2294 => caps2294.check s
  | 2295 => caps2295.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2294 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2296

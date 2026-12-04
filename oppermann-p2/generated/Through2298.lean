import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2296
import FiveCheckpoint2298
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2298

def initial : PackedState := FiveCheckpoint2296.packed
def ending : PackedState := FiveCheckpoint2298.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2296 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2296.bin"
def caps2297 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2297.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2296 => caps2296.check s
  | 2297 => caps2297.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2296 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2298

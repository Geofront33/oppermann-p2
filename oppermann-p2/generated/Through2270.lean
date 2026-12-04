import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2268
import FiveCheckpoint2270
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2270

def initial : PackedState := FiveCheckpoint2268.packed
def ending : PackedState := FiveCheckpoint2270.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2268 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2268.bin"
def caps2269 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2269.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2268 => caps2268.check s
  | 2269 => caps2269.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2268 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2270

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2392
import FiveCheckpoint2394
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2394

def initial : PackedState := FiveCheckpoint2392.packed
def ending : PackedState := FiveCheckpoint2394.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2392 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2392.bin"
def caps2393 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2393.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2392 => caps2392.check s
  | 2393 => caps2393.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2392 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2394

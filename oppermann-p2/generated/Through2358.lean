import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2356
import FiveCheckpoint2358
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2358

def initial : PackedState := FiveCheckpoint2356.packed
def ending : PackedState := FiveCheckpoint2358.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2356 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2356.bin"
def caps2357 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2357.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2356 => caps2356.check s
  | 2357 => caps2357.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2356 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2358

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2358
import FiveCheckpoint2360
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2360

def initial : PackedState := FiveCheckpoint2358.packed
def ending : PackedState := FiveCheckpoint2360.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2358 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2358.bin"
def caps2359 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2359.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2358 => caps2358.check s
  | 2359 => caps2359.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2358 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2360

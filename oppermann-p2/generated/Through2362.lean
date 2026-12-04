import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2360
import FiveCheckpoint2362
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2362

def initial : PackedState := FiveCheckpoint2360.packed
def ending : PackedState := FiveCheckpoint2362.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2360 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2360.bin"
def caps2361 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2361.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2360 => caps2360.check s
  | 2361 => caps2361.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2360 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2362

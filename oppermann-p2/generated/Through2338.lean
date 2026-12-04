import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2336
import FiveCheckpoint2338
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2338

def initial : PackedState := FiveCheckpoint2336.packed
def ending : PackedState := FiveCheckpoint2338.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2336 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2336.bin"
def caps2337 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2337.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2336 => caps2336.check s
  | 2337 => caps2337.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2336 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2338

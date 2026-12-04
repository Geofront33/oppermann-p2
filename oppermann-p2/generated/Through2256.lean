import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2254
import FiveCheckpoint2256
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2256

def initial : PackedState := FiveCheckpoint2254.packed
def ending : PackedState := FiveCheckpoint2256.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2254 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2254.bin"
def caps2255 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2255.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2254 => caps2254.check s
  | 2255 => caps2255.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2254 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2256

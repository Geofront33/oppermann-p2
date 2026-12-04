import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2236
import FiveCheckpoint2238
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2238

def initial : PackedState := FiveCheckpoint2236.packed
def ending : PackedState := FiveCheckpoint2238.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2236 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2236.bin"
def caps2237 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2237.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2236 => caps2236.check s
  | 2237 => caps2237.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2236 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2238

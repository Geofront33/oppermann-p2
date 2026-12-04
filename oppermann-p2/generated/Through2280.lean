import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2278
import FiveCheckpoint2280
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2280

def initial : PackedState := FiveCheckpoint2278.packed
def ending : PackedState := FiveCheckpoint2280.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2278 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2278.bin"
def caps2279 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2279.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2278 => caps2278.check s
  | 2279 => caps2279.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2278 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2280

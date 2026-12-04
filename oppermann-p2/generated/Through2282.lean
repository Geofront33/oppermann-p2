import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2280
import FiveCheckpoint2282
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2282

def initial : PackedState := FiveCheckpoint2280.packed
def ending : PackedState := FiveCheckpoint2282.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2280 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2280.bin"
def caps2281 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2281.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2280 => caps2280.check s
  | 2281 => caps2281.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2280 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2282

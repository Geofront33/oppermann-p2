import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2266
import FiveCheckpoint2268
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2268

def initial : PackedState := FiveCheckpoint2266.packed
def ending : PackedState := FiveCheckpoint2268.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2266 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2266.bin"
def caps2267 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2267.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2266 => caps2266.check s
  | 2267 => caps2267.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2266 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2268

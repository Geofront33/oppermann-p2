import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2394
import FiveCheckpoint2396
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2396

def initial : PackedState := FiveCheckpoint2394.packed
def ending : PackedState := FiveCheckpoint2396.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2394 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2394.bin"
def caps2395 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2395.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2394 => caps2394.check s
  | 2395 => caps2395.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2394 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2396

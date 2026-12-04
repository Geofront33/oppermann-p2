import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2396
import FiveCheckpoint2398
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2398

def initial : PackedState := FiveCheckpoint2396.packed
def ending : PackedState := FiveCheckpoint2398.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2396 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2396.bin"
def caps2397 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2397.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2396 => caps2396.check s
  | 2397 => caps2397.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2396 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2398

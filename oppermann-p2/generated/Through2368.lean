import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2366
import FiveCheckpoint2368
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2368

def initial : PackedState := FiveCheckpoint2366.packed
def ending : PackedState := FiveCheckpoint2368.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2366 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2366.bin"
def caps2367 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2367.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2366 => caps2366.check s
  | 2367 => caps2367.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2366 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2368

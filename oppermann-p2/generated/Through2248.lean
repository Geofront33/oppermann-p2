import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2246
import FiveCheckpoint2248
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2248

def initial : PackedState := FiveCheckpoint2246.packed
def ending : PackedState := FiveCheckpoint2248.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2246 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2246.bin"
def caps2247 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2247.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2246 => caps2246.check s
  | 2247 => caps2247.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2246 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2248

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2244
import FiveCheckpoint2246
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2246

def initial : PackedState := FiveCheckpoint2244.packed
def ending : PackedState := FiveCheckpoint2246.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2244 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2244.bin"
def caps2245 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2245.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2244 => caps2244.check s
  | 2245 => caps2245.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2244 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2246

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2304
import FiveCheckpoint2306
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2306

def initial : PackedState := FiveCheckpoint2304.packed
def ending : PackedState := FiveCheckpoint2306.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2304 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2304.bin"
def caps2305 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2305.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2304 => caps2304.check s
  | 2305 => caps2305.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2304 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2306

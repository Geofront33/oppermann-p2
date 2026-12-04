import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2292
import FiveCheckpoint2294
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2294

def initial : PackedState := FiveCheckpoint2292.packed
def ending : PackedState := FiveCheckpoint2294.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2292 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2292.bin"
def caps2293 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2293.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2292 => caps2292.check s
  | 2293 => caps2293.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2292 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2294

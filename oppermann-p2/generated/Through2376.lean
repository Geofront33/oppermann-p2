import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2374
import FiveCheckpoint2376
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2376

def initial : PackedState := FiveCheckpoint2374.packed
def ending : PackedState := FiveCheckpoint2376.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2374 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2374.bin"
def caps2375 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2375.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2374 => caps2374.check s
  | 2375 => caps2375.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2374 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2376

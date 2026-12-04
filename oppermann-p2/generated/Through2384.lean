import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2382
import FiveCheckpoint2384
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2384

def initial : PackedState := FiveCheckpoint2382.packed
def ending : PackedState := FiveCheckpoint2384.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2382 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2382.bin"
def caps2383 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2383.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2382 => caps2382.check s
  | 2383 => caps2383.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2382 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2384

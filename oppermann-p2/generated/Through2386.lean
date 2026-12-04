import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2384
import FiveCheckpoint2386
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2386

def initial : PackedState := FiveCheckpoint2384.packed
def ending : PackedState := FiveCheckpoint2386.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2384 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2384.bin"
def caps2385 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2385.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2384 => caps2384.check s
  | 2385 => caps2385.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2384 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2386

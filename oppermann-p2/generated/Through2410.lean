import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2408
import FiveCheckpoint2410
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2410

def initial : PackedState := FiveCheckpoint2408.packed
def ending : PackedState := FiveCheckpoint2410.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2408 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2408.bin"
def caps2409 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2409.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2408 => caps2408.check s
  | 2409 => caps2409.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2408 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2410

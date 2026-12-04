import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2334
import FiveCheckpoint2336
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2336

def initial : PackedState := FiveCheckpoint2334.packed
def ending : PackedState := FiveCheckpoint2336.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2334 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2334.bin"
def caps2335 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2335.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2334 => caps2334.check s
  | 2335 => caps2335.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2334 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2336

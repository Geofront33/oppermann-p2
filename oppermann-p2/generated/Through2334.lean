import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2332
import FiveCheckpoint2334
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2334

def initial : PackedState := FiveCheckpoint2332.packed
def ending : PackedState := FiveCheckpoint2334.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2332 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2332.bin"
def caps2333 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2333.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2332 => caps2332.check s
  | 2333 => caps2333.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2332 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2334

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2318
import FiveCheckpoint2320
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2320

def initial : PackedState := FiveCheckpoint2318.packed
def ending : PackedState := FiveCheckpoint2320.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2318 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2318.bin"
def caps2319 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2319.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2318 => caps2318.check s
  | 2319 => caps2319.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2318 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2320

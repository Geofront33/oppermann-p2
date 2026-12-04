import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2306
import FiveCheckpoint2308
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2308

def initial : PackedState := FiveCheckpoint2306.packed
def ending : PackedState := FiveCheckpoint2308.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2306 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2306.bin"
def caps2307 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2307.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2306 => caps2306.check s
  | 2307 => caps2307.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2306 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2308

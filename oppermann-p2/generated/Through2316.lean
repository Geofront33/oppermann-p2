import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2314
import FiveCheckpoint2316
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2316

def initial : PackedState := FiveCheckpoint2314.packed
def ending : PackedState := FiveCheckpoint2316.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2314 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2314.bin"
def caps2315 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2315.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2314 => caps2314.check s
  | 2315 => caps2315.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2314 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2316

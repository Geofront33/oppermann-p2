import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2352
import FiveCheckpoint2354
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2354

def initial : PackedState := FiveCheckpoint2352.packed
def ending : PackedState := FiveCheckpoint2354.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2352 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2352.bin"
def caps2353 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2353.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2352 => caps2352.check s
  | 2353 => caps2353.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2352 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2354

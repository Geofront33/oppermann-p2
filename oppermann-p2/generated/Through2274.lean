import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2272
import FiveCheckpoint2274
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2274

def initial : PackedState := FiveCheckpoint2272.packed
def ending : PackedState := FiveCheckpoint2274.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2272 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2272.bin"
def caps2273 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2273.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2272 => caps2272.check s
  | 2273 => caps2273.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2272 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2274

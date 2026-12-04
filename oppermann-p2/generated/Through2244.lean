import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2242
import FiveCheckpoint2244
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2244

def initial : PackedState := FiveCheckpoint2242.packed
def ending : PackedState := FiveCheckpoint2244.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2242 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2242.bin"
def caps2243 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2243.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2242 => caps2242.check s
  | 2243 => caps2243.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2242 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2244

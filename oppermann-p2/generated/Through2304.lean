import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2302
import FiveCheckpoint2304
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2304

def initial : PackedState := FiveCheckpoint2302.packed
def ending : PackedState := FiveCheckpoint2304.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2302 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2302.bin"
def caps2303 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2303.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2302 => caps2302.check s
  | 2303 => caps2303.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2302 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2304

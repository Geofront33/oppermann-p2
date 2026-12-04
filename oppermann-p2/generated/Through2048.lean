import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2046
import FiveCheckpoint2048
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2048

def initial : PackedState := FiveCheckpoint2046.packed
def ending : PackedState := FiveCheckpoint2048.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2046 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2046.bin"
def caps2047 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2047.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2046 => caps2046.check s
  | 2047 => caps2047.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2046 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2048

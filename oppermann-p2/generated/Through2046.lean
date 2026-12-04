import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2044
import FiveCheckpoint2046
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2046

def initial : PackedState := FiveCheckpoint2044.packed
def ending : PackedState := FiveCheckpoint2046.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2044 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2044.bin"
def caps2045 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2045.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2044 => caps2044.check s
  | 2045 => caps2045.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2044 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2046

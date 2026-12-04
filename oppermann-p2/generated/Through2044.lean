import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2042
import FiveCheckpoint2044
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2044

def initial : PackedState := FiveCheckpoint2042.packed
def ending : PackedState := FiveCheckpoint2044.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2042 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2042.bin"
def caps2043 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2043.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2042 => caps2042.check s
  | 2043 => caps2043.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2042 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2044

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2132
import FiveCheckpoint2134
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2134

def initial : PackedState := FiveCheckpoint2132.packed
def ending : PackedState := FiveCheckpoint2134.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2132 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2132.bin"
def caps2133 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2133.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2132 => caps2132.check s
  | 2133 => caps2133.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2132 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2134

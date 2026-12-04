import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2112
import FiveCheckpoint2114
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2114

def initial : PackedState := FiveCheckpoint2112.packed
def ending : PackedState := FiveCheckpoint2114.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2112 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2112.bin"
def caps2113 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2113.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2112 => caps2112.check s
  | 2113 => caps2113.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2112 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2114

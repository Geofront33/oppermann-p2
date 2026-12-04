import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1064
import FiveCheckpoint1066
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1066

def initial : PackedState := FiveCheckpoint1064.packed
def ending : PackedState := FiveCheckpoint1066.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1064 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1064.bin"
def caps1065 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1065.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1064 => caps1064.check s
  | 1065 => caps1065.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1064 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1066

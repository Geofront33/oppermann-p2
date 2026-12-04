import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1062
import FiveCheckpoint1064
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1064

def initial : PackedState := FiveCheckpoint1062.packed
def ending : PackedState := FiveCheckpoint1064.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1062 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1062.bin"
def caps1063 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1063.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1062 => caps1062.check s
  | 1063 => caps1063.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1062 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1064

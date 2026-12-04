import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1092
import FiveCheckpoint1094
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1094

def initial : PackedState := FiveCheckpoint1092.packed
def ending : PackedState := FiveCheckpoint1094.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1092 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1092.bin"
def caps1093 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1093.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1092 => caps1092.check s
  | 1093 => caps1093.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1092 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1094

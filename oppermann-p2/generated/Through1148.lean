import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1146
import FiveCheckpoint1148
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1148

def initial : PackedState := FiveCheckpoint1146.packed
def ending : PackedState := FiveCheckpoint1148.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1146 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1146.bin"
def caps1147 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1147.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1146 => caps1146.check s
  | 1147 => caps1147.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1146 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1148

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1156
import FiveCheckpoint1158
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1158

def initial : PackedState := FiveCheckpoint1156.packed
def ending : PackedState := FiveCheckpoint1158.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1156 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1156.bin"
def caps1157 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1157.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1156 => caps1156.check s
  | 1157 => caps1157.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1156 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1158

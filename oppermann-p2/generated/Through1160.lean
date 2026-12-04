import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1158
import FiveCheckpoint1160
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1160

def initial : PackedState := FiveCheckpoint1158.packed
def ending : PackedState := FiveCheckpoint1160.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1158 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1158.bin"
def caps1159 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1159.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1158 => caps1158.check s
  | 1159 => caps1159.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1158 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1160

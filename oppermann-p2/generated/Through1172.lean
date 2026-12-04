import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1170
import FiveCheckpoint1172
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1172

def initial : PackedState := FiveCheckpoint1170.packed
def ending : PackedState := FiveCheckpoint1172.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1170 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1170.bin"
def caps1171 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1171.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1170 => caps1170.check s
  | 1171 => caps1171.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1170 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1172

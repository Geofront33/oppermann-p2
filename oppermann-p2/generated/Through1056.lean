import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1054
import FiveCheckpoint1056
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1056

def initial : PackedState := FiveCheckpoint1054.packed
def ending : PackedState := FiveCheckpoint1056.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1054 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1054.bin"
def caps1055 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1055.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1054 => caps1054.check s
  | 1055 => caps1055.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1054 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1056

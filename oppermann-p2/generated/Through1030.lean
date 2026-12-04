import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1028
import FiveCheckpoint1030
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1030

def initial : PackedState := FiveCheckpoint1028.packed
def ending : PackedState := FiveCheckpoint1030.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1028 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1028.bin"
def caps1029 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1029.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1028 => caps1028.check s
  | 1029 => caps1029.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1028 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1030

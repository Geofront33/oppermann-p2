import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1110
import FiveCheckpoint1112
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1112

def initial : PackedState := FiveCheckpoint1110.packed
def ending : PackedState := FiveCheckpoint1112.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1110 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1110.bin"
def caps1111 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1111.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1110 => caps1110.check s
  | 1111 => caps1111.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1110 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1112

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1958
import FiveCheckpoint1960
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1960

def initial : PackedState := FiveCheckpoint1958.packed
def ending : PackedState := FiveCheckpoint1960.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1958 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1958.bin"
def caps1959 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1959.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1958 => caps1958.check s
  | 1959 => caps1959.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1958 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1960

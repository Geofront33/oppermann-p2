import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1956
import FiveCheckpoint1958
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1958

def initial : PackedState := FiveCheckpoint1956.packed
def ending : PackedState := FiveCheckpoint1958.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1956 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1956.bin"
def caps1957 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1957.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1956 => caps1956.check s
  | 1957 => caps1957.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1956 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1958

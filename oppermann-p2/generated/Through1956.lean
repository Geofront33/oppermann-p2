import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1954
import FiveCheckpoint1956
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1956

def initial : PackedState := FiveCheckpoint1954.packed
def ending : PackedState := FiveCheckpoint1956.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1954 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1954.bin"
def caps1955 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1955.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1954 => caps1954.check s
  | 1955 => caps1955.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1954 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1956

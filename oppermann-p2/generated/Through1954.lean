import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1952
import FiveCheckpoint1954
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1954

def initial : PackedState := FiveCheckpoint1952.packed
def ending : PackedState := FiveCheckpoint1954.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1952 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1952.bin"
def caps1953 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1953.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1952 => caps1952.check s
  | 1953 => caps1953.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1952 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1954

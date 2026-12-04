import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1962
import FiveCheckpoint1964
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1964

def initial : PackedState := FiveCheckpoint1962.packed
def ending : PackedState := FiveCheckpoint1964.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1962 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1962.bin"
def caps1963 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1963.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1962 => caps1962.check s
  | 1963 => caps1963.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1962 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1964

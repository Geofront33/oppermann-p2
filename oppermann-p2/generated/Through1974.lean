import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1972
import FiveCheckpoint1974
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1974

def initial : PackedState := FiveCheckpoint1972.packed
def ending : PackedState := FiveCheckpoint1974.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1972 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1972.bin"
def caps1973 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1973.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1972 => caps1972.check s
  | 1973 => caps1973.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1972 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1974

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1966
import FiveCheckpoint1968
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1968

def initial : PackedState := FiveCheckpoint1966.packed
def ending : PackedState := FiveCheckpoint1968.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1966 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1966.bin"
def caps1967 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1967.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1966 => caps1966.check s
  | 1967 => caps1967.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1966 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1968

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1462
import FiveCheckpoint1464
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1464

def initial : PackedState := FiveCheckpoint1462.packed
def ending : PackedState := FiveCheckpoint1464.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1462 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1462.bin"
def caps1463 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1463.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1462 => caps1462.check s
  | 1463 => caps1463.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1462 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1464

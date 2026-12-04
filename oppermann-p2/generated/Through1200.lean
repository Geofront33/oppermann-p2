import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1198
import FiveCheckpoint1200
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1200

def initial : PackedState := FiveCheckpoint1198.packed
def ending : PackedState := FiveCheckpoint1200.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1198 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1198.bin"
def caps1199 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1199.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1198 => caps1198.check s
  | 1199 => caps1199.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1198 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1200

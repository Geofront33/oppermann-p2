import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1222
import FiveCheckpoint1224
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1224

def initial : PackedState := FiveCheckpoint1222.packed
def ending : PackedState := FiveCheckpoint1224.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1222 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1222.bin"
def caps1223 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1223.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1222 => caps1222.check s
  | 1223 => caps1223.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1222 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1224

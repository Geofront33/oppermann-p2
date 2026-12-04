import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1232
import FiveCheckpoint1234
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1234

def initial : PackedState := FiveCheckpoint1232.packed
def ending : PackedState := FiveCheckpoint1234.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1232 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1232.bin"
def caps1233 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1233.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1232 => caps1232.check s
  | 1233 => caps1233.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1232 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1234

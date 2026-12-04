import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1090
import FiveCheckpoint1092
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1092

def initial : PackedState := FiveCheckpoint1090.packed
def ending : PackedState := FiveCheckpoint1092.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1090 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1090.bin"
def caps1091 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1091.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1090 => caps1090.check s
  | 1091 => caps1091.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1090 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1092

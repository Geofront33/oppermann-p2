import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint876
import FiveCheckpoint878
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through878

def initial : PackedState := FiveCheckpoint876.packed
def ending : PackedState := FiveCheckpoint878.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps876 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/876.bin"
def caps877 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/877.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 876 => caps876.check s
  | 877 => caps877.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 876 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through878

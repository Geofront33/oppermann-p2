import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint944
import FiveCheckpoint946
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through946

def initial : PackedState := FiveCheckpoint944.packed
def ending : PackedState := FiveCheckpoint946.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps944 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/944.bin"
def caps945 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/945.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 944 => caps944.check s
  | 945 => caps945.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 944 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through946

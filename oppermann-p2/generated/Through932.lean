import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint930
import FiveCheckpoint932
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through932

def initial : PackedState := FiveCheckpoint930.packed
def ending : PackedState := FiveCheckpoint932.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps930 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/930.bin"
def caps931 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/931.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 930 => caps930.check s
  | 931 => caps931.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 930 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through932

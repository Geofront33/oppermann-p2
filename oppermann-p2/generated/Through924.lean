import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint922
import FiveCheckpoint924
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through924

def initial : PackedState := FiveCheckpoint922.packed
def ending : PackedState := FiveCheckpoint924.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps922 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/922.bin"
def caps923 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/923.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 922 => caps922.check s
  | 923 => caps923.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 922 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through924

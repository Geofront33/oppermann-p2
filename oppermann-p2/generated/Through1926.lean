import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1924
import FiveCheckpoint1926
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1926

def initial : PackedState := FiveCheckpoint1924.packed
def ending : PackedState := FiveCheckpoint1926.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1924 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1924.bin"
def caps1925 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1925.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1924 => caps1924.check s
  | 1925 => caps1925.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1924 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1926

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1930
import FiveCheckpoint1932
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1932

def initial : PackedState := FiveCheckpoint1930.packed
def ending : PackedState := FiveCheckpoint1932.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1930 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1930.bin"
def caps1931 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1931.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1930 => caps1930.check s
  | 1931 => caps1931.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1930 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1932

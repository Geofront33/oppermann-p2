import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1922
import FiveCheckpoint1924
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1924

def initial : PackedState := FiveCheckpoint1922.packed
def ending : PackedState := FiveCheckpoint1924.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1922 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1922.bin"
def caps1923 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1923.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1922 => caps1922.check s
  | 1923 => caps1923.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1922 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1924

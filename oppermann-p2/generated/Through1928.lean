import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1926
import FiveCheckpoint1928
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1928

def initial : PackedState := FiveCheckpoint1926.packed
def ending : PackedState := FiveCheckpoint1928.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1926 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1926.bin"
def caps1927 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1927.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1926 => caps1926.check s
  | 1927 => caps1927.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1926 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1928

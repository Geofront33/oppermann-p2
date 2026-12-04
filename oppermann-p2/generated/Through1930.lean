import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1928
import FiveCheckpoint1930
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1930

def initial : PackedState := FiveCheckpoint1928.packed
def ending : PackedState := FiveCheckpoint1930.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1928 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1928.bin"
def caps1929 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1929.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1928 => caps1928.check s
  | 1929 => caps1929.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1928 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1930

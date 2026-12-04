import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1936
import FiveCheckpoint1938
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1938

def initial : PackedState := FiveCheckpoint1936.packed
def ending : PackedState := FiveCheckpoint1938.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1936 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1936.bin"
def caps1937 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1937.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1936 => caps1936.check s
  | 1937 => caps1937.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1936 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1938

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1934
import FiveCheckpoint1936
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1936

def initial : PackedState := FiveCheckpoint1934.packed
def ending : PackedState := FiveCheckpoint1936.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1934 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1934.bin"
def caps1935 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1935.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1934 => caps1934.check s
  | 1935 => caps1935.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1934 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1936

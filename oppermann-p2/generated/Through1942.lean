import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1940
import FiveCheckpoint1942
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1942

def initial : PackedState := FiveCheckpoint1940.packed
def ending : PackedState := FiveCheckpoint1942.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1940 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1940.bin"
def caps1941 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1941.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1940 => caps1940.check s
  | 1941 => caps1941.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1940 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1942

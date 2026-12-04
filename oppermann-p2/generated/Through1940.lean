import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1938
import FiveCheckpoint1940
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1940

def initial : PackedState := FiveCheckpoint1938.packed
def ending : PackedState := FiveCheckpoint1940.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1938 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1938.bin"
def caps1939 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1939.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1938 => caps1938.check s
  | 1939 => caps1939.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1938 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1940

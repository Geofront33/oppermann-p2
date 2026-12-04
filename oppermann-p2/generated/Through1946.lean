import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1944
import FiveCheckpoint1946
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1946

def initial : PackedState := FiveCheckpoint1944.packed
def ending : PackedState := FiveCheckpoint1946.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1944 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1944.bin"
def caps1945 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1945.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1944 => caps1944.check s
  | 1945 => caps1945.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1944 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1946

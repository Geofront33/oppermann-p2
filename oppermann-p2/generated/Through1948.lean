import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1946
import FiveCheckpoint1948
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1948

def initial : PackedState := FiveCheckpoint1946.packed
def ending : PackedState := FiveCheckpoint1948.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1946 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1946.bin"
def caps1947 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1947.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1946 => caps1946.check s
  | 1947 => caps1947.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1946 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1948

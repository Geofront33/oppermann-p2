import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1882
import FiveCheckpoint1884
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1884

def initial : PackedState := FiveCheckpoint1882.packed
def ending : PackedState := FiveCheckpoint1884.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1882 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1882.bin"
def caps1883 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1883.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1882 => caps1882.check s
  | 1883 => caps1883.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1882 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1884

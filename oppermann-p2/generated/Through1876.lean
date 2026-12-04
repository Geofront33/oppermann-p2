import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1874
import FiveCheckpoint1876
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1876

def initial : PackedState := FiveCheckpoint1874.packed
def ending : PackedState := FiveCheckpoint1876.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1874 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1874.bin"
def caps1875 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1875.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1874 => caps1874.check s
  | 1875 => caps1875.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1874 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1876

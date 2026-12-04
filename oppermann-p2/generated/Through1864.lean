import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1862
import FiveCheckpoint1864
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1864

def initial : PackedState := FiveCheckpoint1862.packed
def ending : PackedState := FiveCheckpoint1864.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1862 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1862.bin"
def caps1863 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1863.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1862 => caps1862.check s
  | 1863 => caps1863.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1862 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1864

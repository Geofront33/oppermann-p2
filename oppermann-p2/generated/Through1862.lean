import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1860
import FiveCheckpoint1862
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1862

def initial : PackedState := FiveCheckpoint1860.packed
def ending : PackedState := FiveCheckpoint1862.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1860 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1860.bin"
def caps1861 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1861.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1860 => caps1860.check s
  | 1861 => caps1861.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1860 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1862

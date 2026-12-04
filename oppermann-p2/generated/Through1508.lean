import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1506
import FiveCheckpoint1508
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1508

def initial : PackedState := FiveCheckpoint1506.packed
def ending : PackedState := FiveCheckpoint1508.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1506 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1506.bin"
def caps1507 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1507.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1506 => caps1506.check s
  | 1507 => caps1507.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1506 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1508

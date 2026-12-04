import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1546
import FiveCheckpoint1548
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1548

def initial : PackedState := FiveCheckpoint1546.packed
def ending : PackedState := FiveCheckpoint1548.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1546 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1546.bin"
def caps1547 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1547.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1546 => caps1546.check s
  | 1547 => caps1547.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1546 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1548

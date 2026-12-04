import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1560
import FiveCheckpoint1562
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1562

def initial : PackedState := FiveCheckpoint1560.packed
def ending : PackedState := FiveCheckpoint1562.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1560 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1560.bin"
def caps1561 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1561.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1560 => caps1560.check s
  | 1561 => caps1561.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1560 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1562

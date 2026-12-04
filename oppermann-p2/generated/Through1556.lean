import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1554
import FiveCheckpoint1556
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1556

def initial : PackedState := FiveCheckpoint1554.packed
def ending : PackedState := FiveCheckpoint1556.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1554 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1554.bin"
def caps1555 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1555.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1554 => caps1554.check s
  | 1555 => caps1555.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1554 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1556

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1624
import FiveCheckpoint1626
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1626

def initial : PackedState := FiveCheckpoint1624.packed
def ending : PackedState := FiveCheckpoint1626.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1624 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1624.bin"
def caps1625 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1625.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1624 => caps1624.check s
  | 1625 => caps1625.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1624 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1626

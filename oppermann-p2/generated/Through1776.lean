import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1774
import FiveCheckpoint1776
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1776

def initial : PackedState := FiveCheckpoint1774.packed
def ending : PackedState := FiveCheckpoint1776.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1774 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1774.bin"
def caps1775 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1775.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1774 => caps1774.check s
  | 1775 => caps1775.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1774 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1776

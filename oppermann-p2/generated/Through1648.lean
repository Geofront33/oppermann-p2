import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1646
import FiveCheckpoint1648
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1648

def initial : PackedState := FiveCheckpoint1646.packed
def ending : PackedState := FiveCheckpoint1648.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1646 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1646.bin"
def caps1647 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1647.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1646 => caps1646.check s
  | 1647 => caps1647.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1646 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1648

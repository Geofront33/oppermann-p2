import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1644
import FiveCheckpoint1646
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1646

def initial : PackedState := FiveCheckpoint1644.packed
def ending : PackedState := FiveCheckpoint1646.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1644 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1644.bin"
def caps1645 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1645.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1644 => caps1644.check s
  | 1645 => caps1645.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1644 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1646

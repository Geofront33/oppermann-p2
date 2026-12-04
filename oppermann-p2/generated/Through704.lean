import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint702
import FiveCheckpoint704
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through704

def initial : PackedState := FiveCheckpoint702.packed
def ending : PackedState := FiveCheckpoint704.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps702 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/702.bin"
def caps703 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/703.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 702 => caps702.check s
  | 703 => caps703.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 702 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through704

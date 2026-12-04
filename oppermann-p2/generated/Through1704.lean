import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1702
import FiveCheckpoint1704
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1704

def initial : PackedState := FiveCheckpoint1702.packed
def ending : PackedState := FiveCheckpoint1704.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1702 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1702.bin"
def caps1703 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1703.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1702 => caps1702.check s
  | 1703 => caps1703.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1702 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1704

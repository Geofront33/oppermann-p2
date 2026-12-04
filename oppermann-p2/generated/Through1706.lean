import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1704
import FiveCheckpoint1706
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1706

def initial : PackedState := FiveCheckpoint1704.packed
def ending : PackedState := FiveCheckpoint1706.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1704 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1704.bin"
def caps1705 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1705.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1704 => caps1704.check s
  | 1705 => caps1705.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1704 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1706

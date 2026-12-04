import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1578
import FiveCheckpoint1580
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1580

def initial : PackedState := FiveCheckpoint1578.packed
def ending : PackedState := FiveCheckpoint1580.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1578 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1578.bin"
def caps1579 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1579.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1578 => caps1578.check s
  | 1579 => caps1579.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1578 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1580

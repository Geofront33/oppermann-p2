import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1616
import FiveCheckpoint1618
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1618

def initial : PackedState := FiveCheckpoint1616.packed
def ending : PackedState := FiveCheckpoint1618.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1616 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1616.bin"
def caps1617 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1617.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1616 => caps1616.check s
  | 1617 => caps1617.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1616 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1618

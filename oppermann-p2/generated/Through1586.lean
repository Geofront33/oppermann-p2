import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1584
import FiveCheckpoint1586
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1586

def initial : PackedState := FiveCheckpoint1584.packed
def ending : PackedState := FiveCheckpoint1586.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1584 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1584.bin"
def caps1585 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1585.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1584 => caps1584.check s
  | 1585 => caps1585.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1584 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1586

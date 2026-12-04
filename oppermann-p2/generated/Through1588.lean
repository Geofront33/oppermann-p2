import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1586
import FiveCheckpoint1588
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1588

def initial : PackedState := FiveCheckpoint1586.packed
def ending : PackedState := FiveCheckpoint1588.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1586 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1586.bin"
def caps1587 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1587.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1586 => caps1586.check s
  | 1587 => caps1587.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1586 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1588

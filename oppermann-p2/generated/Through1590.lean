import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1588
import FiveCheckpoint1590
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1590

def initial : PackedState := FiveCheckpoint1588.packed
def ending : PackedState := FiveCheckpoint1590.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1588 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1588.bin"
def caps1589 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1589.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1588 => caps1588.check s
  | 1589 => caps1589.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1588 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1590

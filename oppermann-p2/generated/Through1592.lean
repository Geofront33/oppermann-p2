import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1590
import FiveCheckpoint1592
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1592

def initial : PackedState := FiveCheckpoint1590.packed
def ending : PackedState := FiveCheckpoint1592.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1590 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1590.bin"
def caps1591 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1591.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1590 => caps1590.check s
  | 1591 => caps1591.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1590 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1592

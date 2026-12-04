import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1764
import FiveCheckpoint1766
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1766

def initial : PackedState := FiveCheckpoint1764.packed
def ending : PackedState := FiveCheckpoint1766.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1764 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1764.bin"
def caps1765 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1765.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1764 => caps1764.check s
  | 1765 => caps1765.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1764 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1766

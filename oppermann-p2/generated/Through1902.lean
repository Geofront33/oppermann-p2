import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1900
import FiveCheckpoint1902
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1902

def initial : PackedState := FiveCheckpoint1900.packed
def ending : PackedState := FiveCheckpoint1902.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1900 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1900.bin"
def caps1901 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1901.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1900 => caps1900.check s
  | 1901 => caps1901.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1900 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1902

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1892
import FiveCheckpoint1894
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1894

def initial : PackedState := FiveCheckpoint1892.packed
def ending : PackedState := FiveCheckpoint1894.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1892 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1892.bin"
def caps1893 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1893.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1892 => caps1892.check s
  | 1893 => caps1893.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1892 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1894

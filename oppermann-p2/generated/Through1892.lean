import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1890
import FiveCheckpoint1892
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1892

def initial : PackedState := FiveCheckpoint1890.packed
def ending : PackedState := FiveCheckpoint1892.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1890 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1890.bin"
def caps1891 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1891.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1890 => caps1890.check s
  | 1891 => caps1891.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1890 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1892

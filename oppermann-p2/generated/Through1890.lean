import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1888
import FiveCheckpoint1890
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1890

def initial : PackedState := FiveCheckpoint1888.packed
def ending : PackedState := FiveCheckpoint1890.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1888 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1888.bin"
def caps1889 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1889.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1888 => caps1888.check s
  | 1889 => caps1889.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1888 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1890

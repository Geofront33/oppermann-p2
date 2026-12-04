import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint992
import FiveCheckpoint994
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through994

def initial : PackedState := FiveCheckpoint992.packed
def ending : PackedState := FiveCheckpoint994.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps992 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/992.bin"
def caps993 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/993.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 992 => caps992.check s
  | 993 => caps993.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 992 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through994

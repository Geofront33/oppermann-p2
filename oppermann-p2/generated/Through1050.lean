import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1048
import FiveCheckpoint1050
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1050

def initial : PackedState := FiveCheckpoint1048.packed
def ending : PackedState := FiveCheckpoint1050.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1048 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1048.bin"
def caps1049 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1049.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1048 => caps1048.check s
  | 1049 => caps1049.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1048 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1050

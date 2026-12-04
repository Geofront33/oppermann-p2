import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1094
import FiveCheckpoint1096
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1096

def initial : PackedState := FiveCheckpoint1094.packed
def ending : PackedState := FiveCheckpoint1096.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1094 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1094.bin"
def caps1095 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1095.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1094 => caps1094.check s
  | 1095 => caps1095.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1094 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1096

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1022
import FiveCheckpoint1024
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1024

def initial : PackedState := FiveCheckpoint1022.packed
def ending : PackedState := FiveCheckpoint1024.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1022 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1022.bin"
def caps1023 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1023.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1022 => caps1022.check s
  | 1023 => caps1023.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1022 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1024

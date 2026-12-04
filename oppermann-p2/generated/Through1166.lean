import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1164
import FiveCheckpoint1166
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1166

def initial : PackedState := FiveCheckpoint1164.packed
def ending : PackedState := FiveCheckpoint1166.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1164 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1164.bin"
def caps1165 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1165.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1164 => caps1164.check s
  | 1165 => caps1165.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1164 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1166

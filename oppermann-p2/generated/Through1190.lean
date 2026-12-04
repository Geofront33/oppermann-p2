import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1188
import FiveCheckpoint1190
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1190

def initial : PackedState := FiveCheckpoint1188.packed
def ending : PackedState := FiveCheckpoint1190.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1188 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1188.bin"
def caps1189 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1189.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1188 => caps1188.check s
  | 1189 => caps1189.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1188 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1190

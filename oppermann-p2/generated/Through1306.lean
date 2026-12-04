import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1304
import FiveCheckpoint1306
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1306

def initial : PackedState := FiveCheckpoint1304.packed
def ending : PackedState := FiveCheckpoint1306.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1304 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1304.bin"
def caps1305 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1305.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1304 => caps1304.check s
  | 1305 => caps1305.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1304 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1306

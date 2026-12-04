import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1306
import FiveCheckpoint1308
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1308

def initial : PackedState := FiveCheckpoint1306.packed
def ending : PackedState := FiveCheckpoint1308.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1306 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1306.bin"
def caps1307 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1307.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1306 => caps1306.check s
  | 1307 => caps1307.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1306 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1308

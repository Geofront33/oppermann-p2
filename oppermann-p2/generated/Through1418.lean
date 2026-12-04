import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1416
import FiveCheckpoint1418
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1418

def initial : PackedState := FiveCheckpoint1416.packed
def ending : PackedState := FiveCheckpoint1418.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1416 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1416.bin"
def caps1417 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1417.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1416 => caps1416.check s
  | 1417 => caps1417.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1416 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1418

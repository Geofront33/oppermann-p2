import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1438
import FiveCheckpoint1440
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1440

def initial : PackedState := FiveCheckpoint1438.packed
def ending : PackedState := FiveCheckpoint1440.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1438 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1438.bin"
def caps1439 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1439.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1438 => caps1438.check s
  | 1439 => caps1439.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1438 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1440

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1436
import FiveCheckpoint1438
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1438

def initial : PackedState := FiveCheckpoint1436.packed
def ending : PackedState := FiveCheckpoint1438.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1436 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1436.bin"
def caps1437 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1437.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1436 => caps1436.check s
  | 1437 => caps1437.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1436 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1438

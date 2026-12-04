import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1452
import FiveCheckpoint1454
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1454

def initial : PackedState := FiveCheckpoint1452.packed
def ending : PackedState := FiveCheckpoint1454.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1452 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1452.bin"
def caps1453 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1453.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1452 => caps1452.check s
  | 1453 => caps1453.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1452 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1454

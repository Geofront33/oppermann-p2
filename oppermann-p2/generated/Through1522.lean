import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1520
import FiveCheckpoint1522
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1522

def initial : PackedState := FiveCheckpoint1520.packed
def ending : PackedState := FiveCheckpoint1522.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1520 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1520.bin"
def caps1521 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1521.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1520 => caps1520.check s
  | 1521 => caps1521.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1520 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1522

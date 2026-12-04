import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1564
import FiveCheckpoint1566
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1566

def initial : PackedState := FiveCheckpoint1564.packed
def ending : PackedState := FiveCheckpoint1566.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1564 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1564.bin"
def caps1565 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1565.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1564 => caps1564.check s
  | 1565 => caps1565.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1564 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1566

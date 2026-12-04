import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1626
import FiveCheckpoint1628
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1628

def initial : PackedState := FiveCheckpoint1626.packed
def ending : PackedState := FiveCheckpoint1628.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1626 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1626.bin"
def caps1627 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1627.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1626 => caps1626.check s
  | 1627 => caps1627.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1626 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1628

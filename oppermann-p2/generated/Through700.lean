import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint698
import FiveCheckpoint700
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through700

def initial : PackedState := FiveCheckpoint698.packed
def ending : PackedState := FiveCheckpoint700.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps698 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/698.bin"
def caps699 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/699.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 698 => caps698.check s
  | 699 => caps699.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 698 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through700

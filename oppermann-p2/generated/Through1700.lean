import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1698
import FiveCheckpoint1700
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1700

def initial : PackedState := FiveCheckpoint1698.packed
def ending : PackedState := FiveCheckpoint1700.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1698 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1698.bin"
def caps1699 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1699.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1698 => caps1698.check s
  | 1699 => caps1699.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1698 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1700

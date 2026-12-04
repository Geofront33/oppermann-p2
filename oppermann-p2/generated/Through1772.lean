import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1770
import FiveCheckpoint1772
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1772

def initial : PackedState := FiveCheckpoint1770.packed
def ending : PackedState := FiveCheckpoint1772.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1770 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1770.bin"
def caps1771 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1771.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1770 => caps1770.check s
  | 1771 => caps1771.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1770 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1772

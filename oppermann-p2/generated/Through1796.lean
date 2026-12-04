import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1794
import FiveCheckpoint1796
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1796

def initial : PackedState := FiveCheckpoint1794.packed
def ending : PackedState := FiveCheckpoint1796.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1794 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1794.bin"
def caps1795 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1795.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1794 => caps1794.check s
  | 1795 => caps1795.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1794 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1796

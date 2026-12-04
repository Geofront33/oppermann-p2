import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1796
import FiveCheckpoint1798
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1798

def initial : PackedState := FiveCheckpoint1796.packed
def ending : PackedState := FiveCheckpoint1798.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1796 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1796.bin"
def caps1797 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1797.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1796 => caps1796.check s
  | 1797 => caps1797.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1796 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1798

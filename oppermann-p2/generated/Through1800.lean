import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1798
import FiveCheckpoint1800
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1800

def initial : PackedState := FiveCheckpoint1798.packed
def ending : PackedState := FiveCheckpoint1800.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1798 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1798.bin"
def caps1799 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1799.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1798 => caps1798.check s
  | 1799 => caps1799.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1798 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1800

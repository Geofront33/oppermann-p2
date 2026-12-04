import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1790
import FiveCheckpoint1792
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1792

def initial : PackedState := FiveCheckpoint1790.packed
def ending : PackedState := FiveCheckpoint1792.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1790 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1790.bin"
def caps1791 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1791.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1790 => caps1790.check s
  | 1791 => caps1791.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1790 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1792

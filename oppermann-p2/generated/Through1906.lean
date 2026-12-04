import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1904
import FiveCheckpoint1906
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1906

def initial : PackedState := FiveCheckpoint1904.packed
def ending : PackedState := FiveCheckpoint1906.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1904 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1904.bin"
def caps1905 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1905.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1904 => caps1904.check s
  | 1905 => caps1905.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1904 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1906

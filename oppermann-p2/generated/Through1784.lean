import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1782
import FiveCheckpoint1784
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1784

def initial : PackedState := FiveCheckpoint1782.packed
def ending : PackedState := FiveCheckpoint1784.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1782 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1782.bin"
def caps1783 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1783.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1782 => caps1782.check s
  | 1783 => caps1783.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1782 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1784

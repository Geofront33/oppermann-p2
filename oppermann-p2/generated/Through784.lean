import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint782
import FiveCheckpoint784
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through784

def initial : PackedState := FiveCheckpoint782.packed
def ending : PackedState := FiveCheckpoint784.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps782 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/782.bin"
def caps783 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/783.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 782 => caps782.check s
  | 783 => caps783.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 782 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through784

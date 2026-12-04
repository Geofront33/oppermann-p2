import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1808
import FiveCheckpoint1810
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1810

def initial : PackedState := FiveCheckpoint1808.packed
def ending : PackedState := FiveCheckpoint1810.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1808 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1808.bin"
def caps1809 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1809.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1808 => caps1808.check s
  | 1809 => caps1809.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1808 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1810

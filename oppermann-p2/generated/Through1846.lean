import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1844
import FiveCheckpoint1846
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1846

def initial : PackedState := FiveCheckpoint1844.packed
def ending : PackedState := FiveCheckpoint1846.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1844 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1844.bin"
def caps1845 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1845.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1844 => caps1844.check s
  | 1845 => caps1845.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1844 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1846

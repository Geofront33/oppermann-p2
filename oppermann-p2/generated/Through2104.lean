import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2102
import FiveCheckpoint2104
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2104

def initial : PackedState := FiveCheckpoint2102.packed
def ending : PackedState := FiveCheckpoint2104.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2102 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2102.bin"
def caps2103 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2103.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2102 => caps2102.check s
  | 2103 => caps2103.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2102 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2104

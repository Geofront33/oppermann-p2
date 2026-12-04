import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2040
import FiveCheckpoint2042
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2042

def initial : PackedState := FiveCheckpoint2040.packed
def ending : PackedState := FiveCheckpoint2042.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2040 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2040.bin"
def caps2041 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2041.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2040 => caps2040.check s
  | 2041 => caps2041.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2040 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2042

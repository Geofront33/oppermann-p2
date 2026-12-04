import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2052
import FiveCheckpoint2054
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2054

def initial : PackedState := FiveCheckpoint2052.packed
def ending : PackedState := FiveCheckpoint2054.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2052 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2052.bin"
def caps2053 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2053.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2052 => caps2052.check s
  | 2053 => caps2053.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2052 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2054

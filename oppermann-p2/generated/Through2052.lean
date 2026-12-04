import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2050
import FiveCheckpoint2052
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2052

def initial : PackedState := FiveCheckpoint2050.packed
def ending : PackedState := FiveCheckpoint2052.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2050 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2050.bin"
def caps2051 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2051.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2050 => caps2050.check s
  | 2051 => caps2051.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2050 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2052

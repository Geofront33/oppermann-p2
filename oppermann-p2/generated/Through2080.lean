import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2078
import FiveCheckpoint2080
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2080

def initial : PackedState := FiveCheckpoint2078.packed
def ending : PackedState := FiveCheckpoint2080.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2078 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2078.bin"
def caps2079 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2079.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2078 => caps2078.check s
  | 2079 => caps2079.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2078 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2080

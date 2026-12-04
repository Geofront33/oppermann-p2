import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2142
import FiveCheckpoint2144
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2144

def initial : PackedState := FiveCheckpoint2142.packed
def ending : PackedState := FiveCheckpoint2144.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2142 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2142.bin"
def caps2143 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2143.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2142 => caps2142.check s
  | 2143 => caps2143.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2142 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2144

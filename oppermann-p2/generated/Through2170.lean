import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2168
import FiveCheckpoint2170
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2170

def initial : PackedState := FiveCheckpoint2168.packed
def ending : PackedState := FiveCheckpoint2170.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2168 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2168.bin"
def caps2169 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2169.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2168 => caps2168.check s
  | 2169 => caps2169.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2168 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2170

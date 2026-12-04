import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2066
import FiveCheckpoint2068
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2068

def initial : PackedState := FiveCheckpoint2066.packed
def ending : PackedState := FiveCheckpoint2068.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2066 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2066.bin"
def caps2067 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2067.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2066 => caps2066.check s
  | 2067 => caps2067.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2066 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2068

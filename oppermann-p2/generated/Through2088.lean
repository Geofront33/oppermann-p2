import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2086
import FiveCheckpoint2088
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2088

def initial : PackedState := FiveCheckpoint2086.packed
def ending : PackedState := FiveCheckpoint2088.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2086 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2086.bin"
def caps2087 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2087.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2086 => caps2086.check s
  | 2087 => caps2087.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2086 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2088

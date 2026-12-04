import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2190
import FiveCheckpoint2192
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2192

def initial : PackedState := FiveCheckpoint2190.packed
def ending : PackedState := FiveCheckpoint2192.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2190 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2190.bin"
def caps2191 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2191.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2190 => caps2190.check s
  | 2191 => caps2191.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2190 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2192

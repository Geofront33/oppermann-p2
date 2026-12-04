import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2240
import FiveCheckpoint2242
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2242

def initial : PackedState := FiveCheckpoint2240.packed
def ending : PackedState := FiveCheckpoint2242.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2240 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2240.bin"
def caps2241 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2241.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2240 => caps2240.check s
  | 2241 => caps2241.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2240 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2242

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2074
import FiveCheckpoint2076
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2076

def initial : PackedState := FiveCheckpoint2074.packed
def ending : PackedState := FiveCheckpoint2076.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2074 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2074.bin"
def caps2075 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2075.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2074 => caps2074.check s
  | 2075 => caps2075.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2074 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2076

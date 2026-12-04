import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2180
import FiveCheckpoint2182
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2182

def initial : PackedState := FiveCheckpoint2180.packed
def ending : PackedState := FiveCheckpoint2182.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2180 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2180.bin"
def caps2181 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2181.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2180 => caps2180.check s
  | 2181 => caps2181.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2180 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2182

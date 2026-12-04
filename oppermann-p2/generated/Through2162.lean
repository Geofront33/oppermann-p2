import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2160
import FiveCheckpoint2162
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2162

def initial : PackedState := FiveCheckpoint2160.packed
def ending : PackedState := FiveCheckpoint2162.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2160 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2160.bin"
def caps2161 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2161.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2160 => caps2160.check s
  | 2161 => caps2161.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2160 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2162

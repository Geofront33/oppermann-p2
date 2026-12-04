import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2250
import FiveCheckpoint2252
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2252

def initial : PackedState := FiveCheckpoint2250.packed
def ending : PackedState := FiveCheckpoint2252.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2250 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2250.bin"
def caps2251 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2251.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2250 => caps2250.check s
  | 2251 => caps2251.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2250 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2252

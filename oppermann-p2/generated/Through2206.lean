import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2204
import FiveCheckpoint2206
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2206

def initial : PackedState := FiveCheckpoint2204.packed
def ending : PackedState := FiveCheckpoint2206.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2204 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2204.bin"
def caps2205 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2205.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2204 => caps2204.check s
  | 2205 => caps2205.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2204 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2206

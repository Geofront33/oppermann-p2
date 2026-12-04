import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2340
import FiveCheckpoint2342
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2342

def initial : PackedState := FiveCheckpoint2340.packed
def ending : PackedState := FiveCheckpoint2342.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2340 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2340.bin"
def caps2341 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2341.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2340 => caps2340.check s
  | 2341 => caps2341.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2340 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2342

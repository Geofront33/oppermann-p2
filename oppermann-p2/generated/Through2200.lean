import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2198
import FiveCheckpoint2200
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2200

def initial : PackedState := FiveCheckpoint2198.packed
def ending : PackedState := FiveCheckpoint2200.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2198 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2198.bin"
def caps2199 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2199.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2198 => caps2198.check s
  | 2199 => caps2199.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2198 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2200

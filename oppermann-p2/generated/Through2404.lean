import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2402
import FiveCheckpoint2404
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2404

def initial : PackedState := FiveCheckpoint2402.packed
def ending : PackedState := FiveCheckpoint2404.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2402 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2402.bin"
def caps2403 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2403.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2402 => caps2402.check s
  | 2403 => caps2403.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2402 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2404

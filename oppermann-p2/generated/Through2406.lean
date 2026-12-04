import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2404
import FiveCheckpoint2406
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2406

def initial : PackedState := FiveCheckpoint2404.packed
def ending : PackedState := FiveCheckpoint2406.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2404 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2404.bin"
def caps2405 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2405.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2404 => caps2404.check s
  | 2405 => caps2405.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2404 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2406

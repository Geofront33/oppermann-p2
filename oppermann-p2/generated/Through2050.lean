import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2048
import FiveCheckpoint2050
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2050

def initial : PackedState := FiveCheckpoint2048.packed
def ending : PackedState := FiveCheckpoint2050.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2048 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2048.bin"
def caps2049 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2049.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2048 => caps2048.check s
  | 2049 => caps2049.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2048 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2050

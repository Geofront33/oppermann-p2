import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2330
import FiveCheckpoint2332
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2332

def initial : PackedState := FiveCheckpoint2330.packed
def ending : PackedState := FiveCheckpoint2332.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2330 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2330.bin"
def caps2331 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2331.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2330 => caps2330.check s
  | 2331 => caps2331.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2330 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2332

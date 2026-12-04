import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2100
import FiveCheckpoint2102
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2102

def initial : PackedState := FiveCheckpoint2100.packed
def ending : PackedState := FiveCheckpoint2102.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2100 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2100.bin"
def caps2101 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2101.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2100 => caps2100.check s
  | 2101 => caps2101.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2100 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2102

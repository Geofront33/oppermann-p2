import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1114
import FiveCheckpoint1116
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1116

def initial : PackedState := FiveCheckpoint1114.packed
def ending : PackedState := FiveCheckpoint1116.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1114 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1114.bin"
def caps1115 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1115.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1114 => caps1114.check s
  | 1115 => caps1115.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1114 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1116

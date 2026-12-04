import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1148
import FiveCheckpoint1150
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1150

def initial : PackedState := FiveCheckpoint1148.packed
def ending : PackedState := FiveCheckpoint1150.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1148 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1148.bin"
def caps1149 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1149.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1148 => caps1148.check s
  | 1149 => caps1149.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1148 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1150

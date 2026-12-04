import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1074
import FiveCheckpoint1076
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1076

def initial : PackedState := FiveCheckpoint1074.packed
def ending : PackedState := FiveCheckpoint1076.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1074 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1074.bin"
def caps1075 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1075.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1074 => caps1074.check s
  | 1075 => caps1075.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1074 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1076

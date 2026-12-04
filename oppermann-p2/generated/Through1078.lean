import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1076
import FiveCheckpoint1078
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1078

def initial : PackedState := FiveCheckpoint1076.packed
def ending : PackedState := FiveCheckpoint1078.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1076 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1076.bin"
def caps1077 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1077.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1076 => caps1076.check s
  | 1077 => caps1077.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1076 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1078

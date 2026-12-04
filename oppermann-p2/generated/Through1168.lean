import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1166
import FiveCheckpoint1168
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1168

def initial : PackedState := FiveCheckpoint1166.packed
def ending : PackedState := FiveCheckpoint1168.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1166 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1166.bin"
def caps1167 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1167.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1166 => caps1166.check s
  | 1167 => caps1167.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1166 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1168

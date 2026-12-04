import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1244
import FiveCheckpoint1246
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1246

def initial : PackedState := FiveCheckpoint1244.packed
def ending : PackedState := FiveCheckpoint1246.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1244 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1244.bin"
def caps1245 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1245.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1244 => caps1244.check s
  | 1245 => caps1245.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1244 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1246

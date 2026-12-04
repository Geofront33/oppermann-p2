import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1176
import FiveCheckpoint1178
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1178

def initial : PackedState := FiveCheckpoint1176.packed
def ending : PackedState := FiveCheckpoint1178.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1176 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1176.bin"
def caps1177 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1177.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1176 => caps1176.check s
  | 1177 => caps1177.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1176 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1178

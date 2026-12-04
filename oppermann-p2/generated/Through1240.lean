import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1238
import FiveCheckpoint1240
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1240

def initial : PackedState := FiveCheckpoint1238.packed
def ending : PackedState := FiveCheckpoint1240.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1238 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1238.bin"
def caps1239 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1239.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1238 => caps1238.check s
  | 1239 => caps1239.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1238 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1240

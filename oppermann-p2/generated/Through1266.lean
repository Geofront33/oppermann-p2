import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1264
import FiveCheckpoint1266
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1266

def initial : PackedState := FiveCheckpoint1264.packed
def ending : PackedState := FiveCheckpoint1266.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1264 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1264.bin"
def caps1265 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1265.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1264 => caps1264.check s
  | 1265 => caps1265.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1264 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1266

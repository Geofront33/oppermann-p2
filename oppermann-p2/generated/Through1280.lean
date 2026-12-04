import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1278
import FiveCheckpoint1280
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1280

def initial : PackedState := FiveCheckpoint1278.packed
def ending : PackedState := FiveCheckpoint1280.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1278 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1278.bin"
def caps1279 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1279.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1278 => caps1278.check s
  | 1279 => caps1279.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1278 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1280

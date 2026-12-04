import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1328
import FiveCheckpoint1330
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1330

def initial : PackedState := FiveCheckpoint1328.packed
def ending : PackedState := FiveCheckpoint1330.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1328 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1328.bin"
def caps1329 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1329.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1328 => caps1328.check s
  | 1329 => caps1329.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1328 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1330

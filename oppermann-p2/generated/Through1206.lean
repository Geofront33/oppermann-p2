import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1204
import FiveCheckpoint1206
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1206

def initial : PackedState := FiveCheckpoint1204.packed
def ending : PackedState := FiveCheckpoint1206.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1204 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1204.bin"
def caps1205 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1205.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1204 => caps1204.check s
  | 1205 => caps1205.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1204 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1206

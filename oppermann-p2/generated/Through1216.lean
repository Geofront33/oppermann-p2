import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1214
import FiveCheckpoint1216
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1216

def initial : PackedState := FiveCheckpoint1214.packed
def ending : PackedState := FiveCheckpoint1216.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1214 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1214.bin"
def caps1215 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1215.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1214 => caps1214.check s
  | 1215 => caps1215.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1214 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1216

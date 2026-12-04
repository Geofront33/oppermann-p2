import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1252
import FiveCheckpoint1254
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1254

def initial : PackedState := FiveCheckpoint1252.packed
def ending : PackedState := FiveCheckpoint1254.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1252 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1252.bin"
def caps1253 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1253.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1252 => caps1252.check s
  | 1253 => caps1253.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1252 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1254

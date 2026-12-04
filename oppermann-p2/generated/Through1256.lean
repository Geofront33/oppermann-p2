import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1254
import FiveCheckpoint1256
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1256

def initial : PackedState := FiveCheckpoint1254.packed
def ending : PackedState := FiveCheckpoint1256.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1254 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1254.bin"
def caps1255 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1255.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1254 => caps1254.check s
  | 1255 => caps1255.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1254 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1256

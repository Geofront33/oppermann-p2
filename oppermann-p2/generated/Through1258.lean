import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1256
import FiveCheckpoint1258
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1258

def initial : PackedState := FiveCheckpoint1256.packed
def ending : PackedState := FiveCheckpoint1258.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1256 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1256.bin"
def caps1257 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1257.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1256 => caps1256.check s
  | 1257 => caps1257.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1256 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1258

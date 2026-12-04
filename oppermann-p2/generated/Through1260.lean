import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1258
import FiveCheckpoint1260
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1260

def initial : PackedState := FiveCheckpoint1258.packed
def ending : PackedState := FiveCheckpoint1260.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1258 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1258.bin"
def caps1259 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1259.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1258 => caps1258.check s
  | 1259 => caps1259.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1258 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1260

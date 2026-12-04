import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1316
import FiveCheckpoint1318
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1318

def initial : PackedState := FiveCheckpoint1316.packed
def ending : PackedState := FiveCheckpoint1318.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1316 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1316.bin"
def caps1317 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1317.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1316 => caps1316.check s
  | 1317 => caps1317.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1316 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1318

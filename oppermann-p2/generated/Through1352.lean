import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1350
import FiveCheckpoint1352
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1352

def initial : PackedState := FiveCheckpoint1350.packed
def ending : PackedState := FiveCheckpoint1352.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1350 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1350.bin"
def caps1351 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1351.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1350 => caps1350.check s
  | 1351 => caps1351.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1350 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1352

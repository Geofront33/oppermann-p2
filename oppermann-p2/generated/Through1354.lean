import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1352
import FiveCheckpoint1354
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1354

def initial : PackedState := FiveCheckpoint1352.packed
def ending : PackedState := FiveCheckpoint1354.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1352 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1352.bin"
def caps1353 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1353.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1352 => caps1352.check s
  | 1353 => caps1353.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1352 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1354

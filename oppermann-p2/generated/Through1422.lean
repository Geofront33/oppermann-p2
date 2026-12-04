import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1420
import FiveCheckpoint1422
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1422

def initial : PackedState := FiveCheckpoint1420.packed
def ending : PackedState := FiveCheckpoint1422.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1420 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1420.bin"
def caps1421 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1421.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1420 => caps1420.check s
  | 1421 => caps1421.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1420 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1422

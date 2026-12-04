import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2038
import FiveCheckpoint2040
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2040

def initial : PackedState := FiveCheckpoint2038.packed
def ending : PackedState := FiveCheckpoint2040.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2038 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2038.bin"
def caps2039 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2039.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2038 => caps2038.check s
  | 2039 => caps2039.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2038 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2040

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1730
import FiveCheckpoint1732
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1732

def initial : PackedState := FiveCheckpoint1730.packed
def ending : PackedState := FiveCheckpoint1732.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1730 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1730.bin"
def caps1731 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1731.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1730 => caps1730.check s
  | 1731 => caps1731.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1730 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1732

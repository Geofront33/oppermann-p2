import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1732
import FiveCheckpoint1734
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1734

def initial : PackedState := FiveCheckpoint1732.packed
def ending : PackedState := FiveCheckpoint1734.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1732 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1732.bin"
def caps1733 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1733.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1732 => caps1732.check s
  | 1733 => caps1733.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1732 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1734

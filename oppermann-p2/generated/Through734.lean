import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint732
import FiveCheckpoint734
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through734

def initial : PackedState := FiveCheckpoint732.packed
def ending : PackedState := FiveCheckpoint734.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps732 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/732.bin"
def caps733 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/733.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 732 => caps732.check s
  | 733 => caps733.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 732 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through734

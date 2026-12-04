import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint762
import FiveCheckpoint764
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through764

def initial : PackedState := FiveCheckpoint762.packed
def ending : PackedState := FiveCheckpoint764.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps762 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/762.bin"
def caps763 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/763.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 762 => caps762.check s
  | 763 => caps763.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 762 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through764

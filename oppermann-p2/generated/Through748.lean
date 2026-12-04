import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint746
import FiveCheckpoint748
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through748

def initial : PackedState := FiveCheckpoint746.packed
def ending : PackedState := FiveCheckpoint748.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps746 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/746.bin"
def caps747 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/747.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 746 => caps746.check s
  | 747 => caps747.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 746 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through748

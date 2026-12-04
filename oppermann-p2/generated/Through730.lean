import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint728
import FiveCheckpoint730
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through730

def initial : PackedState := FiveCheckpoint728.packed
def ending : PackedState := FiveCheckpoint730.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps728 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/728.bin"
def caps729 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/729.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 728 => caps728.check s
  | 729 => caps729.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 728 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through730

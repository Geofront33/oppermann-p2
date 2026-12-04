import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint848
import FiveCheckpoint850
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through850

def initial : PackedState := FiveCheckpoint848.packed
def ending : PackedState := FiveCheckpoint850.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps848 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/848.bin"
def caps849 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/849.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 848 => caps848.check s
  | 849 => caps849.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 848 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through850

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint806
import FiveCheckpoint808
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through808

def initial : PackedState := FiveCheckpoint806.packed
def ending : PackedState := FiveCheckpoint808.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps806 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/806.bin"
def caps807 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/807.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 806 => caps806.check s
  | 807 => caps807.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 806 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through808

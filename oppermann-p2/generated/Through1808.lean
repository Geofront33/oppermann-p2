import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1806
import FiveCheckpoint1808
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1808

def initial : PackedState := FiveCheckpoint1806.packed
def ending : PackedState := FiveCheckpoint1808.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1806 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1806.bin"
def caps1807 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1807.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1806 => caps1806.check s
  | 1807 => caps1807.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1806 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1808

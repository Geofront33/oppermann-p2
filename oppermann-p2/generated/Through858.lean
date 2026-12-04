import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint856
import FiveCheckpoint858
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through858

def initial : PackedState := FiveCheckpoint856.packed
def ending : PackedState := FiveCheckpoint858.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps856 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/856.bin"
def caps857 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/857.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 856 => caps856.check s
  | 857 => caps857.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 856 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through858

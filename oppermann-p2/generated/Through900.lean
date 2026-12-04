import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint898
import FiveCheckpoint900
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through900

def initial : PackedState := FiveCheckpoint898.packed
def ending : PackedState := FiveCheckpoint900.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps898 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/898.bin"
def caps899 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/899.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 898 => caps898.check s
  | 899 => caps899.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 898 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through900

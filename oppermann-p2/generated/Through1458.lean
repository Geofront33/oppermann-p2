import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1456
import FiveCheckpoint1458
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1458

def initial : PackedState := FiveCheckpoint1456.packed
def ending : PackedState := FiveCheckpoint1458.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1456 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1456.bin"
def caps1457 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1457.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1456 => caps1456.check s
  | 1457 => caps1457.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1456 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1458

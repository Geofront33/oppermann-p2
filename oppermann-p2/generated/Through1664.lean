import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1662
import FiveCheckpoint1664
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1664

def initial : PackedState := FiveCheckpoint1662.packed
def ending : PackedState := FiveCheckpoint1664.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1662 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1662.bin"
def caps1663 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1663.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1662 => caps1662.check s
  | 1663 => caps1663.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1662 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1664

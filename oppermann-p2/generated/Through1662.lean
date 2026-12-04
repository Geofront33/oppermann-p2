import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1660
import FiveCheckpoint1662
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1662

def initial : PackedState := FiveCheckpoint1660.packed
def ending : PackedState := FiveCheckpoint1662.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1660 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1660.bin"
def caps1661 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1661.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1660 => caps1660.check s
  | 1661 => caps1661.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1660 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1662

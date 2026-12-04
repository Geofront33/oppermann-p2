import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1598
import FiveCheckpoint1600
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1600

def initial : PackedState := FiveCheckpoint1598.packed
def ending : PackedState := FiveCheckpoint1600.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1598 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1598.bin"
def caps1599 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1599.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1598 => caps1598.check s
  | 1599 => caps1599.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1598 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1600

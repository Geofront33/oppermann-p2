import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1654
import FiveCheckpoint1656
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1656

def initial : PackedState := FiveCheckpoint1654.packed
def ending : PackedState := FiveCheckpoint1656.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1654 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1654.bin"
def caps1655 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1655.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1654 => caps1654.check s
  | 1655 => caps1655.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1654 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1656

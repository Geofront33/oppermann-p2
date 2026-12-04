import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1766
import FiveCheckpoint1768
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1768

def initial : PackedState := FiveCheckpoint1766.packed
def ending : PackedState := FiveCheckpoint1768.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1766 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1766.bin"
def caps1767 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1767.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1766 => caps1766.check s
  | 1767 => caps1767.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1766 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1768

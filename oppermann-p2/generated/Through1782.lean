import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1780
import FiveCheckpoint1782
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1782

def initial : PackedState := FiveCheckpoint1780.packed
def ending : PackedState := FiveCheckpoint1782.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1780 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1780.bin"
def caps1781 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1781.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1780 => caps1780.check s
  | 1781 => caps1781.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1780 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1782

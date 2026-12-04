import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1832
import FiveCheckpoint1834
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1834

def initial : PackedState := FiveCheckpoint1832.packed
def ending : PackedState := FiveCheckpoint1834.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1832 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1832.bin"
def caps1833 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1833.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1832 => caps1832.check s
  | 1833 => caps1833.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1832 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1834

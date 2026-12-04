import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1810
import FiveCheckpoint1812
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1812

def initial : PackedState := FiveCheckpoint1810.packed
def ending : PackedState := FiveCheckpoint1812.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1810 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1810.bin"
def caps1811 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1811.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1810 => caps1810.check s
  | 1811 => caps1811.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1810 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1812

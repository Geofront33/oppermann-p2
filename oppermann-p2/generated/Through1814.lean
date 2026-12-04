import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1812
import FiveCheckpoint1814
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1814

def initial : PackedState := FiveCheckpoint1812.packed
def ending : PackedState := FiveCheckpoint1814.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1812 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1812.bin"
def caps1813 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1813.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1812 => caps1812.check s
  | 1813 => caps1813.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1812 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1814

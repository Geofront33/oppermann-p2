import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1828
import FiveCheckpoint1830
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1830

def initial : PackedState := FiveCheckpoint1828.packed
def ending : PackedState := FiveCheckpoint1830.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1828 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1828.bin"
def caps1829 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1829.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1828 => caps1828.check s
  | 1829 => caps1829.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1828 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1830

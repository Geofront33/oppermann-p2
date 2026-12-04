import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1846
import FiveCheckpoint1848
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1848

def initial : PackedState := FiveCheckpoint1846.packed
def ending : PackedState := FiveCheckpoint1848.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1846 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1846.bin"
def caps1847 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1847.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1846 => caps1846.check s
  | 1847 => caps1847.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1846 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1848

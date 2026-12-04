import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1676
import FiveCheckpoint1678
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1678

def initial : PackedState := FiveCheckpoint1676.packed
def ending : PackedState := FiveCheckpoint1678.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1676 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1676.bin"
def caps1677 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1677.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1676 => caps1676.check s
  | 1677 => caps1677.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1676 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1678

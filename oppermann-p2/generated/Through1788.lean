import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1786
import FiveCheckpoint1788
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1788

def initial : PackedState := FiveCheckpoint1786.packed
def ending : PackedState := FiveCheckpoint1788.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1786 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1786.bin"
def caps1787 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1787.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1786 => caps1786.check s
  | 1787 => caps1787.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1786 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1788

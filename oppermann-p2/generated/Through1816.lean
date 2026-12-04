import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1814
import FiveCheckpoint1816
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1816

def initial : PackedState := FiveCheckpoint1814.packed
def ending : PackedState := FiveCheckpoint1816.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1814 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1814.bin"
def caps1815 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1815.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1814 => caps1814.check s
  | 1815 => caps1815.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1814 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1816

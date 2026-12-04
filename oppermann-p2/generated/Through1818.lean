import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1816
import FiveCheckpoint1818
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1818

def initial : PackedState := FiveCheckpoint1816.packed
def ending : PackedState := FiveCheckpoint1818.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1816 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1816.bin"
def caps1817 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1817.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1816 => caps1816.check s
  | 1817 => caps1817.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1816 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1818

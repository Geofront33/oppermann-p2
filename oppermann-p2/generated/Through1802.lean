import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1800
import FiveCheckpoint1802
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1802

def initial : PackedState := FiveCheckpoint1800.packed
def ending : PackedState := FiveCheckpoint1802.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1800 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1800.bin"
def caps1801 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1801.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1800 => caps1800.check s
  | 1801 => caps1801.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1800 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1802

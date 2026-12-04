import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint678
import FiveCheckpoint680
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through680

def initial : PackedState := FiveCheckpoint678.packed
def ending : PackedState := FiveCheckpoint680.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps678 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/678.bin"
def caps679 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/679.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 678 => caps678.check s
  | 679 => caps679.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 678 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through680

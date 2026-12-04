import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint902
import FiveCheckpoint904
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through904

def initial : PackedState := FiveCheckpoint902.packed
def ending : PackedState := FiveCheckpoint904.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps902 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/902.bin"
def caps903 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/903.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 902 => caps902.check s
  | 903 => caps903.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 902 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through904

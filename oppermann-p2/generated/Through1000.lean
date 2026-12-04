import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint998
import FiveCheckpoint1000
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1000

def initial : PackedState := FiveCheckpoint998.packed
def ending : PackedState := FiveCheckpoint1000.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps998 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/998.bin"
def caps999 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/999.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 998 => caps998.check s
  | 999 => caps999.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 998 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1000

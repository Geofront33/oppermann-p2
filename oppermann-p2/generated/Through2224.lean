import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2222
import FiveCheckpoint2224
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2224

def initial : PackedState := FiveCheckpoint2222.packed
def ending : PackedState := FiveCheckpoint2224.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2222 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2222.bin"
def caps2223 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2223.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2222 => caps2222.check s
  | 2223 => caps2223.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2222 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2224

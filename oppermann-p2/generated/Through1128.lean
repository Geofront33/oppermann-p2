import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1126
import FiveCheckpoint1128
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1128

def initial : PackedState := FiveCheckpoint1126.packed
def ending : PackedState := FiveCheckpoint1128.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1126 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1126.bin"
def caps1127 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1127.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1126 => caps1126.check s
  | 1127 => caps1127.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1126 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1128

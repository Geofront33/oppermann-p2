import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint820
import FiveCheckpoint822
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through822

def initial : PackedState := FiveCheckpoint820.packed
def ending : PackedState := FiveCheckpoint822.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps820 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/820.bin"
def caps821 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/821.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 820 => caps820.check s
  | 821 => caps821.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 820 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through822

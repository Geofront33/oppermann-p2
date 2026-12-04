import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint934
import FiveCheckpoint936
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through936

def initial : PackedState := FiveCheckpoint934.packed
def ending : PackedState := FiveCheckpoint936.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps934 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/934.bin"
def caps935 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/935.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 934 => caps934.check s
  | 935 => caps935.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 934 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through936

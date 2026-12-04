import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint938
import FiveCheckpoint940
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through940

def initial : PackedState := FiveCheckpoint938.packed
def ending : PackedState := FiveCheckpoint940.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps938 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/938.bin"
def caps939 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/939.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 938 => caps938.check s
  | 939 => caps939.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 938 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through940

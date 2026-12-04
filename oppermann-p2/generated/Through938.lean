import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint936
import FiveCheckpoint938
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through938

def initial : PackedState := FiveCheckpoint936.packed
def ending : PackedState := FiveCheckpoint938.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps936 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/936.bin"
def caps937 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/937.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 936 => caps936.check s
  | 937 => caps937.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 936 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through938

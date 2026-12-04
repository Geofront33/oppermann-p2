import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint964
import FiveCheckpoint966
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through966

def initial : PackedState := FiveCheckpoint964.packed
def ending : PackedState := FiveCheckpoint966.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps964 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/964.bin"
def caps965 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/965.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 964 => caps964.check s
  | 965 => caps965.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 964 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through966

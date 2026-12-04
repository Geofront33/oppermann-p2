import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint894
import FiveCheckpoint896
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through896

def initial : PackedState := FiveCheckpoint894.packed
def ending : PackedState := FiveCheckpoint896.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps894 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/894.bin"
def caps895 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/895.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 894 => caps894.check s
  | 895 => caps895.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 894 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through896

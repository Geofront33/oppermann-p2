import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint994
import FiveCheckpoint996
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through996

def initial : PackedState := FiveCheckpoint994.packed
def ending : PackedState := FiveCheckpoint996.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps994 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/994.bin"
def caps995 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/995.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 994 => caps994.check s
  | 995 => caps995.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 994 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through996

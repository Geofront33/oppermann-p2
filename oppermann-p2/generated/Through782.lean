import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint780
import FiveCheckpoint782
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through782

def initial : PackedState := FiveCheckpoint780.packed
def ending : PackedState := FiveCheckpoint782.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps780 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/780.bin"
def caps781 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/781.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 780 => caps780.check s
  | 781 => caps781.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 780 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through782

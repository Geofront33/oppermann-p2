import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2030
import FiveCheckpoint2032
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2032

def initial : PackedState := FiveCheckpoint2030.packed
def ending : PackedState := FiveCheckpoint2032.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2030 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2030.bin"
def caps2031 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2031.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2030 => caps2030.check s
  | 2031 => caps2031.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2030 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2032

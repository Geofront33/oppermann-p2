import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2032
import FiveCheckpoint2034
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2034

def initial : PackedState := FiveCheckpoint2032.packed
def ending : PackedState := FiveCheckpoint2034.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2032 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2032.bin"
def caps2033 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2033.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2032 => caps2032.check s
  | 2033 => caps2033.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2032 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2034

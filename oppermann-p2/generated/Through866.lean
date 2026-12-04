import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint864
import FiveCheckpoint866
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through866

def initial : PackedState := FiveCheckpoint864.packed
def ending : PackedState := FiveCheckpoint866.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps864 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/864.bin"
def caps865 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/865.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 864 => caps864.check s
  | 865 => caps865.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 864 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through866

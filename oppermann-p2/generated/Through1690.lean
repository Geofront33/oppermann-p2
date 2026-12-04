import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1688
import FiveCheckpoint1690
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1690

def initial : PackedState := FiveCheckpoint1688.packed
def ending : PackedState := FiveCheckpoint1690.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1688 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1688.bin"
def caps1689 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1689.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1688 => caps1688.check s
  | 1689 => caps1689.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1688 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1690

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1714
import FiveCheckpoint1716
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1716

def initial : PackedState := FiveCheckpoint1714.packed
def ending : PackedState := FiveCheckpoint1716.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1714 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1714.bin"
def caps1715 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1715.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1714 => caps1714.check s
  | 1715 => caps1715.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1714 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1716

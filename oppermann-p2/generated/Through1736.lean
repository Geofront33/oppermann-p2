import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1734
import FiveCheckpoint1736
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1736

def initial : PackedState := FiveCheckpoint1734.packed
def ending : PackedState := FiveCheckpoint1736.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1734 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1734.bin"
def caps1735 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1735.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1734 => caps1734.check s
  | 1735 => caps1735.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1734 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1736

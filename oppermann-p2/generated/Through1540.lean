import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1538
import FiveCheckpoint1540
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1540

def initial : PackedState := FiveCheckpoint1538.packed
def ending : PackedState := FiveCheckpoint1540.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1538 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1538.bin"
def caps1539 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1539.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1538 => caps1538.check s
  | 1539 => caps1539.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1538 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1540

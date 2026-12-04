import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1582
import FiveCheckpoint1584
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1584

def initial : PackedState := FiveCheckpoint1582.packed
def ending : PackedState := FiveCheckpoint1584.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1582 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1582.bin"
def caps1583 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1583.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1582 => caps1582.check s
  | 1583 => caps1583.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1582 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1584

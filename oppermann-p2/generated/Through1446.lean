import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1444
import FiveCheckpoint1446
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1446

def initial : PackedState := FiveCheckpoint1444.packed
def ending : PackedState := FiveCheckpoint1446.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1444 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1444.bin"
def caps1445 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1445.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1444 => caps1444.check s
  | 1445 => caps1445.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1444 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1446

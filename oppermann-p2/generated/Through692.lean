import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint690
import FiveCheckpoint692
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through692

def initial : PackedState := FiveCheckpoint690.packed
def ending : PackedState := FiveCheckpoint692.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps690 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/690.bin"
def caps691 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/691.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 690 => caps690.check s
  | 691 => caps691.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 690 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through692

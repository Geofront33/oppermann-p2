import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint846
import FiveCheckpoint848
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through848

def initial : PackedState := FiveCheckpoint846.packed
def ending : PackedState := FiveCheckpoint848.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps846 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/846.bin"
def caps847 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/847.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 846 => caps846.check s
  | 847 => caps847.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 846 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through848

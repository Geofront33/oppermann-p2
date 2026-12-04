import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1536
import FiveCheckpoint1538
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1538

def initial : PackedState := FiveCheckpoint1536.packed
def ending : PackedState := FiveCheckpoint1538.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1536 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1536.bin"
def caps1537 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1537.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1536 => caps1536.check s
  | 1537 => caps1537.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1536 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1538

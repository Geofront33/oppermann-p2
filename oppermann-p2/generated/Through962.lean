import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint960
import FiveCheckpoint962
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through962

def initial : PackedState := FiveCheckpoint960.packed
def ending : PackedState := FiveCheckpoint962.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps960 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/960.bin"
def caps961 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/961.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 960 => caps960.check s
  | 961 => caps961.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 960 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through962

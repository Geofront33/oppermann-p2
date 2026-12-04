import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2170
import FiveCheckpoint2172
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2172

def initial : PackedState := FiveCheckpoint2170.packed
def ending : PackedState := FiveCheckpoint2172.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2170 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2170.bin"
def caps2171 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2171.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2170 => caps2170.check s
  | 2171 => caps2171.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2170 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2172

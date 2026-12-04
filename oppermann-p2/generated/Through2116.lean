import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2114
import FiveCheckpoint2116
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2116

def initial : PackedState := FiveCheckpoint2114.packed
def ending : PackedState := FiveCheckpoint2116.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2114 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2114.bin"
def caps2115 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2115.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2114 => caps2114.check s
  | 2115 => caps2115.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2114 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2116

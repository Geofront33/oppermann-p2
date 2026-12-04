import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2154
import FiveCheckpoint2156
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2156

def initial : PackedState := FiveCheckpoint2154.packed
def ending : PackedState := FiveCheckpoint2156.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2154 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2154.bin"
def caps2155 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2155.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2154 => caps2154.check s
  | 2155 => caps2155.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2154 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2156

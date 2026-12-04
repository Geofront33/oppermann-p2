import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2152
import FiveCheckpoint2154
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2154

def initial : PackedState := FiveCheckpoint2152.packed
def ending : PackedState := FiveCheckpoint2154.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2152 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2152.bin"
def caps2153 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2153.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2152 => caps2152.check s
  | 2153 => caps2153.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2152 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2154

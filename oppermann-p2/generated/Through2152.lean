import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2150
import FiveCheckpoint2152
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2152

def initial : PackedState := FiveCheckpoint2150.packed
def ending : PackedState := FiveCheckpoint2152.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2150 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2150.bin"
def caps2151 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2151.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2150 => caps2150.check s
  | 2151 => caps2151.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2150 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2152

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2084
import FiveCheckpoint2086
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2086

def initial : PackedState := FiveCheckpoint2084.packed
def ending : PackedState := FiveCheckpoint2086.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2084 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2084.bin"
def caps2085 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2085.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2084 => caps2084.check s
  | 2085 => caps2085.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2084 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2086

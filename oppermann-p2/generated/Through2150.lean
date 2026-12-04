import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2148
import FiveCheckpoint2150
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2150

def initial : PackedState := FiveCheckpoint2148.packed
def ending : PackedState := FiveCheckpoint2150.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2148 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2148.bin"
def caps2149 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2149.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2148 => caps2148.check s
  | 2149 => caps2149.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2148 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2150

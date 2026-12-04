import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2174
import FiveCheckpoint2176
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2176

def initial : PackedState := FiveCheckpoint2174.packed
def ending : PackedState := FiveCheckpoint2176.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2174 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2174.bin"
def caps2175 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2175.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2174 => caps2174.check s
  | 2175 => caps2175.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2174 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2176

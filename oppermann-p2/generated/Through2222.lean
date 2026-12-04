import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2220
import FiveCheckpoint2222
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2222

def initial : PackedState := FiveCheckpoint2220.packed
def ending : PackedState := FiveCheckpoint2222.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2220 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2220.bin"
def caps2221 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2221.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2220 => caps2220.check s
  | 2221 => caps2221.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2220 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2222

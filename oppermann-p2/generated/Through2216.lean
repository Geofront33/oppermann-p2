import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2214
import FiveCheckpoint2216
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2216

def initial : PackedState := FiveCheckpoint2214.packed
def ending : PackedState := FiveCheckpoint2216.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2214 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2214.bin"
def caps2215 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2215.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2214 => caps2214.check s
  | 2215 => caps2215.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2214 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2216

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2004
import FiveCheckpoint2006
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2006

def initial : PackedState := FiveCheckpoint2004.packed
def ending : PackedState := FiveCheckpoint2006.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2004 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2004.bin"
def caps2005 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2005.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2004 => caps2004.check s
  | 2005 => caps2005.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2004 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2006

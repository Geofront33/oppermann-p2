import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2002
import FiveCheckpoint2004
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2004

def initial : PackedState := FiveCheckpoint2002.packed
def ending : PackedState := FiveCheckpoint2004.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2002 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2002.bin"
def caps2003 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2003.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2002 => caps2002.check s
  | 2003 => caps2003.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2002 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2004

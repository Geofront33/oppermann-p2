import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2008
import FiveCheckpoint2010
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2010

def initial : PackedState := FiveCheckpoint2008.packed
def ending : PackedState := FiveCheckpoint2010.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2008 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2008.bin"
def caps2009 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2009.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2008 => caps2008.check s
  | 2009 => caps2009.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2008 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2010

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2010
import FiveCheckpoint2012
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2012

def initial : PackedState := FiveCheckpoint2010.packed
def ending : PackedState := FiveCheckpoint2012.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2010 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2010.bin"
def caps2011 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2011.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2010 => caps2010.check s
  | 2011 => caps2011.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2010 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2012

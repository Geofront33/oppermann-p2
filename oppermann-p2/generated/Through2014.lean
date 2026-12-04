import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2012
import FiveCheckpoint2014
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2014

def initial : PackedState := FiveCheckpoint2012.packed
def ending : PackedState := FiveCheckpoint2014.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2012 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2012.bin"
def caps2013 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2013.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2012 => caps2012.check s
  | 2013 => caps2013.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2012 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2014

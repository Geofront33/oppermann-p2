import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2000
import FiveCheckpoint2002
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2002

def initial : PackedState := FiveCheckpoint2000.packed
def ending : PackedState := FiveCheckpoint2002.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2000 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2000.bin"
def caps2001 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2001.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2000 => caps2000.check s
  | 2001 => caps2001.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2000 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2002

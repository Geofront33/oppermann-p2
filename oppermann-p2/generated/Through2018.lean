import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2016
import FiveCheckpoint2018
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2018

def initial : PackedState := FiveCheckpoint2016.packed
def ending : PackedState := FiveCheckpoint2018.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2016 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2016.bin"
def caps2017 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2017.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2016 => caps2016.check s
  | 2017 => caps2017.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2016 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2018

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1302
import FiveCheckpoint1304
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1304

def initial : PackedState := FiveCheckpoint1302.packed
def ending : PackedState := FiveCheckpoint1304.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1302 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1302.bin"
def caps1303 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1303.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1302 => caps1302.check s
  | 1303 => caps1303.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1302 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1304

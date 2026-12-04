import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1330
import FiveCheckpoint1332
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1332

def initial : PackedState := FiveCheckpoint1330.packed
def ending : PackedState := FiveCheckpoint1332.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1330 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1330.bin"
def caps1331 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1331.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1330 => caps1330.check s
  | 1331 => caps1331.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1330 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1332

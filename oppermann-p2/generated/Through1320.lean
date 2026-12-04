import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1318
import FiveCheckpoint1320
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1320

def initial : PackedState := FiveCheckpoint1318.packed
def ending : PackedState := FiveCheckpoint1320.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1318 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1318.bin"
def caps1319 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1319.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1318 => caps1318.check s
  | 1319 => caps1319.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1318 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1320

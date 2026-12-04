import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1320
import FiveCheckpoint1322
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1322

def initial : PackedState := FiveCheckpoint1320.packed
def ending : PackedState := FiveCheckpoint1322.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1320 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1320.bin"
def caps1321 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1321.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1320 => caps1320.check s
  | 1321 => caps1321.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1320 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1322

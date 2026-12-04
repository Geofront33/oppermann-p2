import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1242
import FiveCheckpoint1244
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1244

def initial : PackedState := FiveCheckpoint1242.packed
def ending : PackedState := FiveCheckpoint1244.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1242 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1242.bin"
def caps1243 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1243.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1242 => caps1242.check s
  | 1243 => caps1243.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1242 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1244

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1384
import FiveCheckpoint1386
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1386

def initial : PackedState := FiveCheckpoint1384.packed
def ending : PackedState := FiveCheckpoint1386.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1384 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1384.bin"
def caps1385 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1385.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1384 => caps1384.check s
  | 1385 => caps1385.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1384 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1386

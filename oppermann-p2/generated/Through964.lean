import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint962
import FiveCheckpoint964
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through964

def initial : PackedState := FiveCheckpoint962.packed
def ending : PackedState := FiveCheckpoint964.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps962 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/962.bin"
def caps963 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/963.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 962 => caps962.check s
  | 963 => caps963.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 962 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through964

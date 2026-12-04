import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint918
import FiveCheckpoint920
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through920

def initial : PackedState := FiveCheckpoint918.packed
def ending : PackedState := FiveCheckpoint920.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps918 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/918.bin"
def caps919 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/919.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 918 => caps918.check s
  | 919 => caps919.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 918 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through920

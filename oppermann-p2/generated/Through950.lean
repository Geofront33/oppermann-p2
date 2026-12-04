import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint948
import FiveCheckpoint950
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through950

def initial : PackedState := FiveCheckpoint948.packed
def ending : PackedState := FiveCheckpoint950.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps948 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/948.bin"
def caps949 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/949.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 948 => caps948.check s
  | 949 => caps949.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 948 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through950

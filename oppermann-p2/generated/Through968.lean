import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint966
import FiveCheckpoint968
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through968

def initial : PackedState := FiveCheckpoint966.packed
def ending : PackedState := FiveCheckpoint968.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps966 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/966.bin"
def caps967 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/967.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 966 => caps966.check s
  | 967 => caps967.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 966 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through968

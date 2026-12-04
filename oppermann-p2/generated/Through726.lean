import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint724
import FiveCheckpoint726
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through726

def initial : PackedState := FiveCheckpoint724.packed
def ending : PackedState := FiveCheckpoint726.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps724 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/724.bin"
def caps725 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/725.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 724 => caps724.check s
  | 725 => caps725.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 724 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through726

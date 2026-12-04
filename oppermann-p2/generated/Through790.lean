import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint788
import FiveCheckpoint790
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through790

def initial : PackedState := FiveCheckpoint788.packed
def ending : PackedState := FiveCheckpoint790.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps788 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/788.bin"
def caps789 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/789.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 788 => caps788.check s
  | 789 => caps789.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 788 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through790

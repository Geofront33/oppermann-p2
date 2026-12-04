import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint974
import FiveCheckpoint976
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through976

def initial : PackedState := FiveCheckpoint974.packed
def ending : PackedState := FiveCheckpoint976.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps974 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/974.bin"
def caps975 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/975.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 974 => caps974.check s
  | 975 => caps975.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 974 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through976

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1664
import FiveCheckpoint1666
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1666

def initial : PackedState := FiveCheckpoint1664.packed
def ending : PackedState := FiveCheckpoint1666.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1664 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1664.bin"
def caps1665 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1665.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1664 => caps1664.check s
  | 1665 => caps1665.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1664 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1666

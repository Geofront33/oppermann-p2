import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint888
import FiveCheckpoint890
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through890

def initial : PackedState := FiveCheckpoint888.packed
def ending : PackedState := FiveCheckpoint890.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps888 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/888.bin"
def caps889 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/889.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 888 => caps888.check s
  | 889 => caps889.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 888 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through890

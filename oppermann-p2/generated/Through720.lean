import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint718
import FiveCheckpoint720
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through720

def initial : PackedState := FiveCheckpoint718.packed
def ending : PackedState := FiveCheckpoint720.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps718 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/718.bin"
def caps719 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/719.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 718 => caps718.check s
  | 719 => caps719.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 718 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through720

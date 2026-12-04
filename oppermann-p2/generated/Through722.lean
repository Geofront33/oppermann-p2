import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint720
import FiveCheckpoint722
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through722

def initial : PackedState := FiveCheckpoint720.packed
def ending : PackedState := FiveCheckpoint722.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps720 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/720.bin"
def caps721 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/721.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 720 => caps720.check s
  | 721 => caps721.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 720 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through722

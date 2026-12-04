import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint684
import FiveCheckpoint686
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through686

def initial : PackedState := FiveCheckpoint684.packed
def ending : PackedState := FiveCheckpoint686.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps684 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/684.bin"
def caps685 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/685.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 684 => caps684.check s
  | 685 => caps685.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 684 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through686

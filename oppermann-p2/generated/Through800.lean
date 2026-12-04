import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint798
import FiveCheckpoint800
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through800

def initial : PackedState := FiveCheckpoint798.packed
def ending : PackedState := FiveCheckpoint800.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps798 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/798.bin"
def caps799 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/799.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 798 => caps798.check s
  | 799 => caps799.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 798 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through800

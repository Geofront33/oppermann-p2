import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint764
import FiveCheckpoint766
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through766

def initial : PackedState := FiveCheckpoint764.packed
def ending : PackedState := FiveCheckpoint766.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps764 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/764.bin"
def caps765 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/765.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 764 => caps764.check s
  | 765 => caps765.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 764 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through766

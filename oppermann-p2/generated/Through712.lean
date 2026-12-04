import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint710
import FiveCheckpoint712
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through712

def initial : PackedState := FiveCheckpoint710.packed
def ending : PackedState := FiveCheckpoint712.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps710 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/710.bin"
def caps711 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/711.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 710 => caps710.check s
  | 711 => caps711.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 710 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through712

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2418
import FiveCheckpoint2420
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2420

def initial : PackedState := FiveCheckpoint2418.packed
def ending : PackedState := FiveCheckpoint2420.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2418 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2418.bin"
def caps2419 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2419.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2418 => caps2418.check s
  | 2419 => caps2419.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2418 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2420

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2286
import FiveCheckpoint2288
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2288

def initial : PackedState := FiveCheckpoint2286.packed
def ending : PackedState := FiveCheckpoint2288.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2286 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2286.bin"
def caps2287 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2287.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2286 => caps2286.check s
  | 2287 => caps2287.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2286 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2288

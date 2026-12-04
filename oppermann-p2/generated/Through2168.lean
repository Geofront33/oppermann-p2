import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2166
import FiveCheckpoint2168
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2168

def initial : PackedState := FiveCheckpoint2166.packed
def ending : PackedState := FiveCheckpoint2168.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2166 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2166.bin"
def caps2167 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2167.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2166 => caps2166.check s
  | 2167 => caps2167.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2166 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2168

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint1914
import FiveCheckpoint1916
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through1916

def initial : PackedState := FiveCheckpoint1914.packed
def ending : PackedState := FiveCheckpoint1916.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps1914 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1914.bin"
def caps1915 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/1915.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 1914 => caps1914.check s
  | 1915 => caps1915.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 1914 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through1916

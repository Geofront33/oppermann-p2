import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint914
import FiveCheckpoint916
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through916

def initial : PackedState := FiveCheckpoint914.packed
def ending : PackedState := FiveCheckpoint916.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps914 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/914.bin"
def caps915 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/915.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 914 => caps914.check s
  | 915 => caps915.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 914 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through916

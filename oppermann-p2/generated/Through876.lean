import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint874
import FiveCheckpoint876
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through876

def initial : PackedState := FiveCheckpoint874.packed
def ending : PackedState := FiveCheckpoint876.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps874 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/874.bin"
def caps875 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/875.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 874 => caps874.check s
  | 875 => caps875.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 874 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through876

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint830
import FiveCheckpoint832
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through832

def initial : PackedState := FiveCheckpoint830.packed
def ending : PackedState := FiveCheckpoint832.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps830 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/830.bin"
def caps831 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/831.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 830 => caps830.check s
  | 831 => caps831.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 830 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through832

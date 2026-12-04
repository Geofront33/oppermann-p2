import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint836
import FiveCheckpoint838
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through838

def initial : PackedState := FiveCheckpoint836.packed
def ending : PackedState := FiveCheckpoint838.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps836 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/836.bin"
def caps837 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/837.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 836 => caps836.check s
  | 837 => caps837.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 836 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through838

import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint786
import FiveCheckpoint788
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through788

def initial : PackedState := FiveCheckpoint786.packed
def ending : PackedState := FiveCheckpoint788.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps786 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/786.bin"
def caps787 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/787.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 786 => caps786.check s
  | 787 => caps787.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 786 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through788

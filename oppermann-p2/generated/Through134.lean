import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through134

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-132.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-134.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps132 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/132.bin"
def caps133 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/133.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 132 => caps132.check s
  | 133 => caps133.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 132 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through134

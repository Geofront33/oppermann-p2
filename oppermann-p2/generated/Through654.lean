import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through654

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-652.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-654.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps652 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/652.bin"
def caps653 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/653.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 652 => caps652.check s
  | 653 => caps653.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 652 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through654

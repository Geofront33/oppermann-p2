import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through596

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-594.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-596.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps594 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/594.bin"
def caps595 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/595.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 594 => caps594.check s
  | 595 => caps595.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 594 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through596

import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through592

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-590.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-592.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps590 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/590.bin"
def caps591 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/591.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 590 => caps590.check s
  | 591 => caps591.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 590 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through592

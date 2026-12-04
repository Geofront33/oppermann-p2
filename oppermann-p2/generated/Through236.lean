import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through236

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-234.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-236.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps234 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/234.bin"
def caps235 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/235.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 234 => caps234.check s
  | 235 => caps235.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 234 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through236

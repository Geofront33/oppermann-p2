import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through570

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-568.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-570.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps568 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/568.bin"
def caps569 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/569.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 568 => caps568.check s
  | 569 => caps569.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 568 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through570

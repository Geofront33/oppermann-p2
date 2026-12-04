import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through588

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-586.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-588.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps586 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/586.bin"
def caps587 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/587.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 586 => caps586.check s
  | 587 => caps587.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 586 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through588

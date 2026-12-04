import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through294

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-292.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-294.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps292 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/292.bin"
def caps293 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/293.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 292 => caps292.check s
  | 293 => caps293.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 292 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through294

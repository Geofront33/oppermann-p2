import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through280

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-278.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-280.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps278 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/278.bin"
def caps279 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/279.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 278 => caps278.check s
  | 279 => caps279.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 278 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through280

import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through416

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-414.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-416.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps414 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/414.bin"
def caps415 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/415.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 414 => caps414.check s
  | 415 => caps415.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 414 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through416

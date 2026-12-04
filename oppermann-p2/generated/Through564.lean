import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through564

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-562.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-564.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps562 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/562.bin"
def caps563 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/563.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 562 => caps562.check s
  | 563 => caps563.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 562 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through564

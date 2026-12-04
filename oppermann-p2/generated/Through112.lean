import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through112

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-110.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-112.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps110 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/110.bin"
def caps111 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/111.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 110 => caps110.check s
  | 111 => caps111.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 110 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through112

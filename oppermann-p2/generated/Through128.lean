import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through128

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-126.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-128.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps126 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/126.bin"
def caps127 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/127.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 126 => caps126.check s
  | 127 => caps127.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 126 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through128

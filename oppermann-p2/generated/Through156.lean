import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through156

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-154.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-156.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps154 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/154.bin"
def caps155 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/155.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 154 => caps154.check s
  | 155 => caps155.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 154 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through156

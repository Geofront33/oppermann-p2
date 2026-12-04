import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through646

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-644.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-646.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps644 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/644.bin"
def caps645 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/645.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 644 => caps644.check s
  | 645 => caps645.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 644 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through646

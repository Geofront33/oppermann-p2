import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through318

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-316.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-318.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps316 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/316.bin"
def caps317 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/317.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 316 => caps316.check s
  | 317 => caps317.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 316 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through318

import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through328

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-326.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-328.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps326 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/326.bin"
def caps327 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/327.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 326 => caps326.check s
  | 327 => caps327.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 326 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through328

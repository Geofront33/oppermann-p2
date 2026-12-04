import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through504

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-502.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-504.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps502 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/502.bin"
def caps503 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/503.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 502 => caps502.check s
  | 503 => caps503.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 502 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through504

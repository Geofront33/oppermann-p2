import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through124

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-122.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-124.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps122 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/122.bin"
def caps123 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/123.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 122 => caps122.check s
  | 123 => caps123.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 122 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through124

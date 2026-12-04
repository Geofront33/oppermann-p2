import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through446

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-444.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-446.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps444 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/444.bin"
def caps445 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/445.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 444 => caps444.check s
  | 445 => caps445.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 444 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through446

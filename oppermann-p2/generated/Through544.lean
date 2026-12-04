import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through544

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-542.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-544.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps542 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/542.bin"
def caps543 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/543.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 542 => caps542.check s
  | 543 => caps543.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 542 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through544

import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through196

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-194.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-196.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps194 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/194.bin"
def caps195 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/195.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 194 => caps194.check s
  | 195 => caps195.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 194 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through196

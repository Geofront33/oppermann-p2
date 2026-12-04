import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through24

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-80-light/checkpoint-20.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-80-light/checkpoint-24.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-80-light/checkpoint-0.bin"
def caps20 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/20.bin"
def caps21 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/21.bin"
def caps22 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/22.bin"
def caps23 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/23.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 20 => caps20.check s
  | 21 => caps21.check s
  | 22 => caps22.check s
  | 23 => caps23.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 20 4 initial) against ending
#print axioms replay

end FivePackedReplay.Through24

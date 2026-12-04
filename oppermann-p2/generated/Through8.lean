import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through8

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-kernel-pilot-observed/checkpoint-0.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-kernel-pilot-observed/checkpoint-8.bin"
def caps0 : Limits := fiveLimits% "data/terminal-five/limits/0.bin"
def caps1 : Limits := fiveLimits% "data/terminal-five/limits/1.bin"
def caps2 : Limits := fiveLimits% "data/terminal-five/limits/2.bin"
def caps3 : Limits := fiveLimits% "data/terminal-five/limits/3.bin"
def caps4 : Limits := fiveLimits% "data/terminal-five/limits/4.bin"
def caps5 : Limits := fiveLimits% "data/terminal-five/limits/5.bin"
def caps6 : Limits := fiveLimits% "data/terminal-five/limits/6.bin"
def caps7 : Limits := fiveLimits% "data/terminal-five/limits/7.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 0 => caps0.check s
  | 1 => caps1.check s
  | 2 => caps2.check s
  | 3 => caps3.check s
  | 4 => caps4.check s
  | 5 => caps5.check s
  | 6 => caps6.check s
  | 7 => caps7.check s
  | _ => false

checkFive% seed startPacked against initial
#print axioms seed
checkFive% replay (runPacked observe 0 8 initial) against ending
#print axioms replay

end FivePackedReplay.Through8

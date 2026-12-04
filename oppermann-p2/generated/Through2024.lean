import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2022
import FiveCheckpoint2024
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2024

def initial : PackedState := FiveCheckpoint2022.packed
def ending : PackedState := FiveCheckpoint2024.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2022 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2022.bin"
def caps2023 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2023.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2022 => caps2022.check s
  | 2023 => caps2023.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2022 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2024

import OppermannP2.HalfGreavesRow38High8

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (238473946009, 98863427091) = (239820803827, 103173621037) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 4736 (0,0) = (239820803827, 103173621037) :=
  @joinHigh rowCost 4224 128 4608 (0,0) (238473946009, 98863427091) (239820803827, 103173621037) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (239820803827, 103173621037) = (241163129045, 107587547247) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 4864 (0,0) = (241163129045, 107587547247) :=
  @joinHigh rowCost 4096 128 4736 (0,0) (239820803827, 103173621037) (241163129045, 107587547247) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (241163129045, 107587547247) = (242468004333, 112108562121) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 4992 (0,0) = (242468004333, 112108562121) :=
  @joinHigh rowCost 3968 128 4864 (0,0) (241163129045, 107587547247) (242468004333, 112108562121) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (242468004333, 112108562121) = (243738260217, 116740315581) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 5120 (0,0) = (243738260217, 116740315581) :=
  @joinHigh rowCost 3840 128 4992 (0,0) (242468004333, 112108562121) (243738260217, 116740315581) throughHigh3968 high3840

end OppermannP2.HalfGreaves.MixedPhysical.Row38

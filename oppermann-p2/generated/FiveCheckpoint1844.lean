import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 651231ab0c660e291e09c61ed219d21664f85431a97b9b5fe5385206e7c563d1 -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint1844.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-1844.bin"

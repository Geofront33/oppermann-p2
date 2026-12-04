import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 b1673aad97685cb57d8b85bf75a5d776821d38c1e61a0f4ec44450fffd9de374 -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint2000.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-2000.bin"

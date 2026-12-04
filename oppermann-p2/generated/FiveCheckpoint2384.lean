import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 fa7f6a7f2111eecd4dc8c873700a1bd522dfad4a67f5f8ec15a7b91cf61a0b60 -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint2384.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-2384.bin"

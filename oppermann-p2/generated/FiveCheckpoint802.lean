import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 b8d9c84214366426e575165b585e6cb23bc29fed27418758c8fd97b3538ec44b -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint802.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-802.bin"

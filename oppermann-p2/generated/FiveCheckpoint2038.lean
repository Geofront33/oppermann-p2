import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 d4761c7004a056be4462b5351585f6b142f5765f71c7a8dd1de7c3ddc6cd46c4 -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint2038.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-2038.bin"

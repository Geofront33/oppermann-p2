import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 5d263346d2e6eba3af0f9519b54550ccd06a01353bf8439988919c123d76e77d -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint1512.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-1512.bin"

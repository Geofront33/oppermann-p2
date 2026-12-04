import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 0e85e5ec3067fcd69864573ade2203b22094e20c33e66e1efbc4affaaddd676f -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint2048.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-2048.bin"

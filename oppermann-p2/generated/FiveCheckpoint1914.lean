import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 b047e7f4febde115ffdd7d13181845580c0d784253e4299f35d56bb2bbc6ff35 -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint1914.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-1914.bin"

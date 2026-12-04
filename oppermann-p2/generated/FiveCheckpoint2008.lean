import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 73efa1468ff0a6452bc63cbb583367286840b238ba12983e6bc64f77088e1578 -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint2008.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-2008.bin"

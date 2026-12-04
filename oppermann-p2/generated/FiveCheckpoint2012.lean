import OppermannP2.HalfTerminalFiveReplayCheck

/- Checkpoint SHA-256 5ec2d157f36e562eb4bbde6a2dec284eba6387e514678d44b3e6b70a177f77b6 -/
open OppermannP2.HalfTerminalFive
set_option Elab.async false
def FiveCheckpoint2012.packed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-2012.bin"

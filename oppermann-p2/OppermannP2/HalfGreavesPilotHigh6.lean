import OppermannP2.HalfGreavesPilotHigh5

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc 1024 128 (373303431026, 174177750400) = (377104735406, 186478945994) := by decide +kernel

theorem throughHigh1024 : highAcc 1024 3200 (0,0) = (377104735406, 186478945994) :=
  @joinHigh 1024 128 3072 (0,0) (373303431026, 174177750400) (377104735406, 186478945994) throughHigh1152 high1024


set_option maxHeartbeats 0 in
private theorem high896 : highAcc 896 128 (377104735406, 186478945994) = (382148620824, 199354914529) := by decide +kernel

theorem throughHigh896 : highAcc 896 3328 (0,0) = (382148620824, 199354914529) :=
  @joinHigh 896 128 3200 (0,0) (377104735406, 186478945994) (382148620824, 199354914529) throughHigh1024 high896


set_option maxHeartbeats 0 in
private theorem high768 : highAcc 768 128 (382148620824, 199354914529) = (385267135821, 212816162376) := by decide +kernel

theorem throughHigh768 : highAcc 768 3456 (0,0) = (385267135821, 212816162376) :=
  @joinHigh 768 128 3328 (0,0) (382148620824, 199354914529) (385267135821, 212816162376) throughHigh896 high768


set_option maxHeartbeats 0 in
private theorem high640 : highAcc 640 128 (385267135821, 212816162376) = (390062149312, 226910494400) := by decide +kernel

theorem throughHigh640 : highAcc 640 3584 (0,0) = (390062149312, 226910494400) :=
  @joinHigh 640 128 3456 (0,0) (385267135821, 212816162376) (390062149312, 226910494400) throughHigh768 high640


end OppermannP2.HalfGreaves.Pilot

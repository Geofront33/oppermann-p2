import OppermannP2.HalfGreavesPilotHigh4

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc 1536 128 (357664645712, 129856598105) = (361172459399, 140276507778) := by decide +kernel

theorem throughHigh1536 : highAcc 1536 2688 (0,0) = (361172459399, 140276507778) :=
  @joinHigh 1536 128 2560 (0,0) (357664645712, 129856598105) (361172459399, 140276507778) throughHigh1664 high1536


set_option maxHeartbeats 0 in
private theorem high1408 : highAcc 1408 128 (361172459399, 140276507778) = (364395806751, 151108105035) := by decide +kernel

theorem throughHigh1408 : highAcc 1408 2816 (0,0) = (364395806751, 151108105035) :=
  @joinHigh 1408 128 2688 (0,0) (361172459399, 140276507778) (364395806751, 151108105035) throughHigh1536 high1408


set_option maxHeartbeats 0 in
private theorem high1280 : highAcc 1280 128 (364395806751, 151108105035) = (368818413254, 162383725144) := by decide +kernel

theorem throughHigh1280 : highAcc 1280 2944 (0,0) = (368818413254, 162383725144) :=
  @joinHigh 1280 128 2816 (0,0) (364395806751, 151108105035) (368818413254, 162383725144) throughHigh1408 high1280


set_option maxHeartbeats 0 in
private theorem high1152 : highAcc 1152 128 (368818413254, 162383725144) = (373303431026, 174177750400) := by decide +kernel

theorem throughHigh1152 : highAcc 1152 3072 (0,0) = (373303431026, 174177750400) :=
  @joinHigh 1152 128 2944 (0,0) (368818413254, 162383725144) (373303431026, 174177750400) throughHigh1280 high1152


end OppermannP2.HalfGreaves.Pilot

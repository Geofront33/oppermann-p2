import OppermannP2.HalfGreavesPilotHigh3

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc 2048 128 (340053349522, 92029318484) = (345078358559, 100928568148) := by decide +kernel

theorem throughHigh2048 : highAcc 2048 2176 (0,0) = (345078358559, 100928568148) :=
  @joinHigh 2048 128 2048 (0,0) (340053349522, 92029318484) (345078358559, 100928568148) throughHigh2176 high2048


set_option maxHeartbeats 0 in
private theorem high1920 : highAcc 1920 128 (345078358559, 100928568148) = (349656621025, 110193608131) := by decide +kernel

theorem throughHigh1920 : highAcc 1920 2304 (0,0) = (349656621025, 110193608131) :=
  @joinHigh 1920 128 2176 (0,0) (345078358559, 100928568148) (349656621025, 110193608131) throughHigh2048 high1920


set_option maxHeartbeats 0 in
private theorem high1792 : highAcc 1792 128 (349656621025, 110193608131) = (353869352319, 119832922038) := by decide +kernel

theorem throughHigh1792 : highAcc 1792 2432 (0,0) = (353869352319, 119832922038) :=
  @joinHigh 1792 128 2304 (0,0) (349656621025, 110193608131) (353869352319, 119832922038) throughHigh1920 high1792


set_option maxHeartbeats 0 in
private theorem high1664 : highAcc 1664 128 (353869352319, 119832922038) = (357664645712, 129856598105) := by decide +kernel

theorem throughHigh1664 : highAcc 1664 2560 (0,0) = (357664645712, 129856598105) :=
  @joinHigh 1664 128 2432 (0,0) (353869352319, 119832922038) (357664645712, 129856598105) throughHigh1792 high1664


end OppermannP2.HalfGreaves.Pilot

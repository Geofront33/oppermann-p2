import OppermannP2.HalfGreavesRow37High7

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (235483244864, 84678010746) = (236872885269, 88716189603) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 4224 (0,0) = (236872885269, 88716189603) :=
  @joinHigh rowCost 4608 128 4096 (0,0) (235483244864, 84678010746) (236872885269, 88716189603) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (236872885269, 88716189603) = (238284670585, 92849271034) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 4352 (0,0) = (238284670585, 92849271034) :=
  @joinHigh rowCost 4480 128 4224 (0,0) (236872885269, 88716189603) (238284670585, 92849271034) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (238284670585, 92849271034) = (239707057957, 97080511504) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 4480 (0,0) = (239707057957, 97080511504) :=
  @joinHigh rowCost 4352 128 4352 (0,0) (238284670585, 92849271034) (239707057957, 97080511504) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (239707057957, 97080511504) = (241094538823, 101413156344) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 4608 (0,0) = (241094538823, 101413156344) :=
  @joinHigh rowCost 4224 128 4480 (0,0) (239707057957, 97080511504) (241094538823, 101413156344) throughHigh4352 high4224

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

import OppermannP2.HalfGreavesRow37High15

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (277614207826, 286353930868) = (279904037211, 296877227933) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 8320 (0,0) = (279904037211, 296877227933) :=
  @joinHigh rowCost 512 128 8192 (0,0) (277614207826, 286353930868) (279904037211, 296877227933) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (279904037211, 296877227933) = (282285007758, 307905116838) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 8448 (0,0) = (282285007758, 307905116838) :=
  @joinHigh rowCost 384 128 8320 (0,0) (279904037211, 296877227933) (282285007758, 307905116838) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (282285007758, 307905116838) = (284750303040, 319482387636) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 8576 (0,0) = (284750303040, 319482387636) :=
  @joinHigh rowCost 256 128 8448 (0,0) (282285007758, 307905116838) (284750303040, 319482387636) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (284750303040, 319482387636) = (287293653809, 331659274118) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 8704 (0,0) = (287293653809, 331659274118) :=
  @joinHigh rowCost 128 128 8576 (0,0) (284750303040, 319482387636) (287293653809, 331659274118) throughHigh256 high128

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

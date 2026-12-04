import OppermannP2.HalfGreavesEleventhHigh6

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (322065961941, 150285731150) = (324001091999, 159137412194) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 3712 (0,0) = (324001091999, 159137412194) :=
  @joinHigh rowCost 1792 128 3584 (0,0) (322065961941, 150285731150) (324001091999, 159137412194) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (324001091999, 159137412194) = (325851371116, 168291787397) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 3840 (0,0) = (325851371116, 168291787397) :=
  @joinHigh rowCost 1664 128 3712 (0,0) (324001091999, 159137412194) (325851371116, 168291787397) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (325851371116, 168291787397) = (327781500243, 177764735678) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 3968 (0,0) = (327781500243, 177764735678) :=
  @joinHigh rowCost 1536 128 3840 (0,0) (325851371116, 168291787397) (327781500243, 177764735678) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (327781500243, 177764735678) = (330655931832, 187591181057) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 4096 (0,0) = (330655931832, 187591181057) :=
  @joinHigh rowCost 1408 128 3968 (0,0) (327781500243, 177764735678) (330655931832, 187591181057) throughHigh1536 high1408

end OppermannP2.HalfGreaves.Reduced.Eleventh

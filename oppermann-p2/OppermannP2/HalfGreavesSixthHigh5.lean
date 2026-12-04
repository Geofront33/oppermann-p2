import OppermannP2.HalfGreavesSixthHigh4

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (327859258570, 106489040497) = (331074754449, 114831280029) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 2688 (0,0) = (331074754449, 114831280029) :=
  @joinHigh rowCost 2176 128 2560 (0,0) (327859258570, 106489040497) (331074754449, 114831280029) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (331074754449, 114831280029) = (334029489522, 123470456792) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 2816 (0,0) = (334029489522, 123470456792) :=
  @joinHigh rowCost 2048 128 2688 (0,0) (331074754449, 114831280029) (334029489522, 123470456792) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (334029489522, 123470456792) = (338083545483, 132427953898) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 2944 (0,0) = (338083545483, 132427953898) :=
  @joinHigh rowCost 1920 128 2816 (0,0) (334029489522, 123470456792) (338083545483, 132427953898) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (338083545483, 132427953898) = (342214136592, 141758279957) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 3072 (0,0) = (342214136592, 141758279957) :=
  @joinHigh rowCost 1792 128 2944 (0,0) (338083545483, 132427953898) (342214136592, 141758279957) throughHigh1920 high1792

end OppermannP2.HalfGreaves.Reduced.Sixth

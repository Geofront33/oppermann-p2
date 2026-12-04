import OppermannP2.HalfGreavesThirdHigh3

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (328121653047, 85032355526) = (332970345978, 93195203630) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 2176 (0,0) = (332970345978, 93195203630) :=
  @joinHigh rowCost 2304 128 2048 (0,0) (328121653047, 85032355526) (332970345978, 93195203630) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (332970345978, 93195203630) = (337387967655, 101682391715) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 2304 (0,0) = (337387967655, 101682391715) :=
  @joinHigh rowCost 2176 128 2176 (0,0) (332970345978, 93195203630) (337387967655, 101682391715) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (337387967655, 101682391715) = (341452883817, 110500192939) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 2432 (0,0) = (341452883817, 110500192939) :=
  @joinHigh rowCost 2048 128 2304 (0,0) (337387967655, 101682391715) (341452883817, 110500192939) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (341452883817, 110500192939) = (345115009021, 119656193950) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 2560 (0,0) = (345115009021, 119656193950) :=
  @joinHigh rowCost 1920 128 2432 (0,0) (341452883817, 110500192939) (345115009021, 119656193950) throughHigh2048 high1920

end OppermannP2.HalfGreaves.Reduced.Third

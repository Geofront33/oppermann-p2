import OppermannP2.HalfGreavesTenthHigh5

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (318257190673, 121932299481) = (320622895132, 130020559444) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 3200 (0,0) = (320622895132, 130020559444) :=
  @joinHigh rowCost 2176 128 3072 (0,0) (318257190673, 121932299481) (320622895132, 130020559444) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (320622895132, 130020559444) = (322880490099, 138378942297) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 3328 (0,0) = (322880490099, 138378942297) :=
  @joinHigh rowCost 2048 128 3200 (0,0) (320622895132, 130020559444) (322880490099, 138378942297) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (322880490099, 138378942297) = (325037863830, 147019321488) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 3456 (0,0) = (325037863830, 147019321488) :=
  @joinHigh rowCost 1920 128 3328 (0,0) (322880490099, 138378942297) (325037863830, 147019321488) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (325037863830, 147019321488) = (327098242597, 155954088124) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 3584 (0,0) = (327098242597, 155954088124) :=
  @joinHigh rowCost 1792 128 3456 (0,0) (325037863830, 147019321488) (327098242597, 155954088124) throughHigh1920 high1792

end OppermannP2.HalfGreaves.Reduced.Tenth

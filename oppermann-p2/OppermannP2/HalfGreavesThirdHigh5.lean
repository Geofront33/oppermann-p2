import OppermannP2.HalfGreavesThirdHigh4

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (345115009021, 119656193950) = (348499741526, 129159430051) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 2688 (0,0) = (348499741526, 129159430051) :=
  @joinHigh rowCost 1792 128 2560 (0,0) (345115009021, 119656193950) (348499741526, 129159430051) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (348499741526, 129159430051) = (351609988970, 139021994732) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 2816 (0,0) = (351609988970, 139021994732) :=
  @joinHigh rowCost 1664 128 2688 (0,0) (348499741526, 129159430051) (351609988970, 139021994732) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (351609988970, 139021994732) = (355877416298, 149271074359) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 2944 (0,0) = (355877416298, 149271074359) :=
  @joinHigh rowCost 1536 128 2816 (0,0) (351609988970, 139021994732) (355877416298, 149271074359) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (355877416298, 149271074359) = (360205065025, 159971655086) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 3072 (0,0) = (360205065025, 159971655086) :=
  @joinHigh rowCost 1408 128 2944 (0,0) (355877416298, 149271074359) (360205065025, 159971655086) throughHigh1536 high1408

end OppermannP2.HalfGreaves.Reduced.Third

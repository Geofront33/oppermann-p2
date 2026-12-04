import OppermannP2.HalfGreavesInitial52High6

namespace OppermannP2.HalfGreaves.Reduced.Initial52

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (412297753263, 261641269801) = (415858720310, 279273973377) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 3712 (0,0) = (415858720310, 279273973377) :=
  @joinHigh rowCost 128 128 3584 (0,0) (412297753263, 261641269801) (415858720310, 279273973377) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (415858720310, 279273973377) = (419554014159, 297829672187) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 3840 (0,0) = (419554014159, 297829672187) :=
  @joinHigh rowCost 0 128 3712 (0,0) (415858720310, 279273973377) (419554014159, 297829672187) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial52

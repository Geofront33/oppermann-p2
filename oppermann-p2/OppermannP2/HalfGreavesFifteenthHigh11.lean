import OppermannP2.HalfGreavesFifteenthHigh10

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (334490630025, 289074284734) = (337130909683, 302783068156) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 5760 (0,0) = (337130909683, 302783068156) :=
  @joinHigh rowCost 256 128 5632 (0,0) (334490630025, 289074284734) (337130909683, 302783068156) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (337130909683, 302783068156) = (339548560011, 317174149282) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 5888 (0,0) = (339548560011, 317174149282) :=
  @joinHigh rowCost 128 128 5760 (0,0) (337130909683, 302783068156) (339548560011, 317174149282) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (339548560011, 317174149282) = (342903775569, 332343463250) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 6016 (0,0) = (342903775569, 332343463250) :=
  @joinHigh rowCost 0 128 5888 (0,0) (339548560011, 317174149282) (342903775569, 332343463250) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Fifteenth

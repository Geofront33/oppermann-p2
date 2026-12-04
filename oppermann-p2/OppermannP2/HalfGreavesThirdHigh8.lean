import OppermannP2.HalfGreavesThirdHigh7

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (389429330615, 264399254042) = (392783009987, 280351166633) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 4224 (0,0) = (392783009987, 280351166633) :=
  @joinHigh rowCost 256 128 4096 (0,0) (389429330615, 264399254042) (392783009987, 280351166633) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (392783009987, 280351166633) = (395432185389, 297122185993) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 4352 (0,0) = (395432185389, 297122185993) :=
  @joinHigh rowCost 128 128 4224 (0,0) (392783009987, 280351166633) (395432185389, 297122185993) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (395432185389, 297122185993) = (398048084906, 314743448748) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 4480 (0,0) = (398048084906, 314743448748) :=
  @joinHigh rowCost 0 128 4352 (0,0) (395432185389, 297122185993) (398048084906, 314743448748) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Third

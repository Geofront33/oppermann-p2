import OppermannP2.HalfGreavesThirdHigh6

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (376375758108, 207559988088) = (379188906752, 220818279801) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 3712 (0,0) = (379188906752, 220818279801) :=
  @joinHigh rowCost 768 128 3584 (0,0) (376375758108, 207559988088) (379188906752, 220818279801) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (379188906752, 220818279801) = (383064482778, 234675094067) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 3840 (0,0) = (383064482778, 234675094067) :=
  @joinHigh rowCost 640 128 3712 (0,0) (379188906752, 220818279801) (383064482778, 234675094067) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (383064482778, 234675094067) = (386243642642, 249192241511) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 3968 (0,0) = (386243642642, 249192241511) :=
  @joinHigh rowCost 512 128 3840 (0,0) (383064482778, 234675094067) (386243642642, 249192241511) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (386243642642, 249192241511) = (389429330615, 264399254042) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 4096 (0,0) = (389429330615, 264399254042) :=
  @joinHigh rowCost 384 128 3968 (0,0) (386243642642, 249192241511) (389429330615, 264399254042) throughHigh512 high384

end OppermannP2.HalfGreaves.Reduced.Third

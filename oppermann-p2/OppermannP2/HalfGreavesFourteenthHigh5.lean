import OppermannP2.HalfGreavesFourteenthHigh4

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (289287581091, 80438143427) = (292124783338, 86559005299) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 2688 (0,0) = (292124783338, 86559005299) :=
  @joinHigh rowCost 3200 128 2560 (0,0) (289287581091, 80438143427) (292124783338, 86559005299) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (292124783338, 86559005299) = (294731902519, 92870115664) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 2816 (0,0) = (294731902519, 92870115664) :=
  @joinHigh rowCost 3072 128 2688 (0,0) (292124783338, 86559005299) (294731902519, 92870115664) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (294731902519, 92870115664) = (297206749065, 99375771870) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 2944 (0,0) = (297206749065, 99375771870) :=
  @joinHigh rowCost 2944 128 2816 (0,0) (294731902519, 92870115664) (297206749065, 99375771870) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (297206749065, 99375771870) = (299536179457, 106081374979) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 3072 (0,0) = (299536179457, 106081374979) :=
  @joinHigh rowCost 2816 128 2944 (0,0) (297206749065, 99375771870) (299536179457, 106081374979) throughHigh2944 high2816

end OppermannP2.HalfGreaves.Reduced.Fourteenth

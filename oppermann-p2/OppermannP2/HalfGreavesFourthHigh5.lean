import OppermannP2.HalfGreavesFourthHigh4

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (339164750245, 115005413855) = (342491125292, 124095689443) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 2688 (0,0) = (342491125292, 124095689443) :=
  @joinHigh rowCost 1920 128 2560 (0,0) (339164750245, 115005413855) (342491125292, 124095689443) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (342491125292, 124095689443) = (345547747781, 133522593876) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 2816 (0,0) = (345547747781, 133522593876) :=
  @joinHigh rowCost 1792 128 2688 (0,0) (342491125292, 124095689443) (345547747781, 133522593876) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (345547747781, 133522593876) = (349741598775, 143311159090) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 2944 (0,0) = (349741598775, 143311159090) :=
  @joinHigh rowCost 1664 128 2816 (0,0) (345547747781, 133522593876) (349741598775, 143311159090) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (349741598775, 143311159090) = (354014624060, 153522916754) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 3072 (0,0) = (354014624060, 153522916754) :=
  @joinHigh rowCost 1536 128 2944 (0,0) (349741598775, 143311159090) (354014624060, 153522916754) throughHigh1664 high1536

end OppermannP2.HalfGreaves.Reduced.Fourth

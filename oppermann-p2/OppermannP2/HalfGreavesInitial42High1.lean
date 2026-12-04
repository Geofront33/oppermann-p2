import OppermannP2.HalfGreavesInitial42High0

namespace OppermannP2.HalfGreaves.Reduced.Initial42

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (293058835806, 22028079944) = (314406262098, 30306704432) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 640 (0,0) = (314406262098, 30306704432) :=
  @joinHigh rowCost 1920 128 512 (0,0) (293058835806, 22028079944) (314406262098, 30306704432) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (314406262098, 30306704432) = (339464236313, 39256778048) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 768 (0,0) = (339464236313, 39256778048) :=
  @joinHigh rowCost 1792 128 640 (0,0) (314406262098, 30306704432) (339464236313, 39256778048) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (339464236313, 39256778048) = (351632165784, 48922084416) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 896 (0,0) = (351632165784, 48922084416) :=
  @joinHigh rowCost 1664 128 768 (0,0) (339464236313, 39256778048) (351632165784, 48922084416) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (351632165784, 48922084416) = (368394151388, 59378363935) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 1024 (0,0) = (368394151388, 59378363935) :=
  @joinHigh rowCost 1536 128 896 (0,0) (351632165784, 48922084416) (368394151388, 59378363935) throughHigh1664 high1536

end OppermannP2.HalfGreaves.Reduced.Initial42

import OppermannP2.HalfGreavesEighthHigh2

namespace OppermannP2.HalfGreaves.Reduced.Eighth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (278412136568, 46424980702) = (284982000900, 52115678495) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 1664 (0,0) = (284982000900, 52115678495) :=
  @joinHigh rowCost 3456 128 1536 (0,0) (278412136568, 46424980702) (284982000900, 52115678495) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (284982000900, 52115678495) = (291324629144, 58059510345) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 1792 (0,0) = (291324629144, 58059510345) :=
  @joinHigh rowCost 3328 128 1664 (0,0) (284982000900, 52115678495) (291324629144, 58059510345) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (291324629144, 58059510345) = (296683798517, 64248856384) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 1920 (0,0) = (296683798517, 64248856384) :=
  @joinHigh rowCost 3200 128 1792 (0,0) (291324629144, 58059510345) (296683798517, 64248856384) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (296683798517, 64248856384) = (301660229414, 70685116376) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 2048 (0,0) = (301660229414, 70685116376) :=
  @joinHigh rowCost 3072 128 1920 (0,0) (296683798517, 64248856384) (301660229414, 70685116376) throughHigh3200 high3072

end OppermannP2.HalfGreaves.Reduced.Eighth

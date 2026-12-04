import OppermannP2.HalfGreavesNinthHigh3

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (296871971805, 68256282589) = (301258884456, 74688573134) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 2176 (0,0) = (301258884456, 74688573134) :=
  @joinHigh rowCost 3072 128 2048 (0,0) (296871971805, 68256282589) (301258884456, 74688573134) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (301258884456, 74688573134) = (305255780260, 81354658297) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 2304 (0,0) = (305255780260, 81354658297) :=
  @joinHigh rowCost 2944 128 2176 (0,0) (301258884456, 74688573134) (305255780260, 81354658297) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (305255780260, 81354658297) = (308933561549, 88256765700) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 2432 (0,0) = (308933561549, 88256765700) :=
  @joinHigh rowCost 2816 128 2304 (0,0) (305255780260, 81354658297) (308933561549, 88256765700) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (308933561549, 88256765700) = (312246912924, 95397911172) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 2560 (0,0) = (312246912924, 95397911172) :=
  @joinHigh rowCost 2688 128 2432 (0,0) (308933561549, 88256765700) (312246912924, 95397911172) throughHigh2816 high2688

end OppermannP2.HalfGreaves.Reduced.Ninth

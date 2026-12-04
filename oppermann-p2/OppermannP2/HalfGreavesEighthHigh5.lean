import OppermannP2.HalfGreavesEighthHigh4

namespace OppermannP2.HalfGreaves.Reduced.Eighth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (317283153455, 98892468065) = (320394923661, 106576453459) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 2688 (0,0) = (320394923661, 106576453459) :=
  @joinHigh rowCost 2432 128 2560 (0,0) (317283153455, 98892468065) (320394923661, 106576453459) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (320394923661, 106576453459) = (323254344698, 114523992786) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 2816 (0,0) = (323254344698, 114523992786) :=
  @joinHigh rowCost 2304 128 2688 (0,0) (320394923661, 106576453459) (323254344698, 114523992786) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (323254344698, 114523992786) = (325968692523, 122743296479) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 2944 (0,0) = (325968692523, 122743296479) :=
  @joinHigh rowCost 2176 128 2816 (0,0) (323254344698, 114523992786) (325968692523, 122743296479) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (325968692523, 122743296479) = (328523551662, 131244245749) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 3072 (0,0) = (328523551662, 131244245749) :=
  @joinHigh rowCost 2048 128 2944 (0,0) (325968692523, 122743296479) (328523551662, 131244245749) throughHigh2176 high2048

end OppermannP2.HalfGreaves.Reduced.Eighth

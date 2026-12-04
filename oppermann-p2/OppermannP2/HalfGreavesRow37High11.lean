import OppermannP2.HalfGreavesRow37High10

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (251313948277, 140164375142) = (252455937275, 145582417214) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 5760 (0,0) = (252455937275, 145582417214) :=
  @joinHigh rowCost 3072 128 5632 (0,0) (251313948277, 140164375142) (252455937275, 145582417214) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (252455937275, 145582417214) = (253577496312, 151144548677) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 5888 (0,0) = (253577496312, 151144548677) :=
  @joinHigh rowCost 2944 128 5760 (0,0) (252455937275, 145582417214) (253577496312, 151144548677) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (253577496312, 151144548677) = (254685688714, 156856557189) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 6016 (0,0) = (254685688714, 156856557189) :=
  @joinHigh rowCost 2816 128 5888 (0,0) (253577496312, 151144548677) (254685688714, 156856557189) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (254685688714, 156856557189) = (255741816127, 162724735220) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 6144 (0,0) = (255741816127, 162724735220) :=
  @joinHigh rowCost 2688 128 6016 (0,0) (254685688714, 156856557189) (255741816127, 162724735220) throughHigh2816 high2688

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

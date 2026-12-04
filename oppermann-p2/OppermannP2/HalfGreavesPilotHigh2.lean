import OppermannP2.HalfGreavesPilotHigh1

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc 3072 128 (281319170151, 33604750715) = (288665686813, 39721330408) := by decide +kernel

theorem throughHigh3072 : highAcc 3072 1152 (0,0) = (288665686813, 39721330408) :=
  @joinHigh 3072 128 1024 (0,0) (281319170151, 33604750715) (288665686813, 39721330408) throughHigh3200 high3072


set_option maxHeartbeats 0 in
private theorem high2944 : highAcc 2944 128 (288665686813, 39721330408) = (295823180465, 46137657103) := by decide +kernel

theorem throughHigh2944 : highAcc 2944 1280 (0,0) = (295823180465, 46137657103) :=
  @joinHigh 2944 128 1152 (0,0) (288665686813, 39721330408) (295823180465, 46137657103) throughHigh3072 high2944


set_option maxHeartbeats 0 in
private theorem high2816 : highAcc 2816 128 (295823180465, 46137657103) = (305408946574, 52887556152) := by decide +kernel

theorem throughHigh2816 : highAcc 2816 1408 (0,0) = (305408946574, 52887556152) :=
  @joinHigh 2816 128 1280 (0,0) (295823180465, 46137657103) (305408946574, 52887556152) throughHigh2944 high2816


set_option maxHeartbeats 0 in
private theorem high2688 : highAcc 2688 128 (305408946574, 52887556152) = (313846408495, 60002018091) := by decide +kernel

theorem throughHigh2688 : highAcc 2688 1536 (0,0) = (313846408495, 60002018091) :=
  @joinHigh 2688 128 1408 (0,0) (305408946574, 52887556152) (313846408495, 60002018091) throughHigh2816 high2688


end OppermannP2.HalfGreaves.Pilot

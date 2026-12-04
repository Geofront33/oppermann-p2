import OppermannP2.HalfGreavesInitial50High4

namespace OppermannP2.HalfGreaves.Reduced.Initial50

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (393431110284, 161995449158) = (397289705339, 175400701067) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 2688 (0,0) = (397289705339, 175400701067) :=
  @joinHigh rowCost 896 128 2560 (0,0) (393431110284, 161995449158) (397289705339, 175400701067) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (397289705339, 175400701067) = (400835387426, 189406504320) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 2816 (0,0) = (400835387426, 189406504320) :=
  @joinHigh rowCost 768 128 2688 (0,0) (397289705339, 175400701067) (400835387426, 189406504320) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (400835387426, 189406504320) = (405700254579, 204065672726) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 2944 (0,0) = (405700254579, 204065672726) :=
  @joinHigh rowCost 640 128 2816 (0,0) (400835387426, 189406504320) (405700254579, 204065672726) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (405700254579, 204065672726) = (410656963910, 219488771554) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 3072 (0,0) = (410656963910, 219488771554) :=
  @joinHigh rowCost 512 128 2944 (0,0) (405700254579, 204065672726) (410656963910, 219488771554) throughHigh640 high512

end OppermannP2.HalfGreaves.Reduced.Initial50

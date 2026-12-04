import OppermannP2.HalfGreavesInitial50High0

namespace OppermannP2.HalfGreaves.Reduced.Initial50

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (246169422077, 15399066779) = (264101260162, 21130077999) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 640 (0,0) = (264101260162, 21130077999) :=
  @joinHigh rowCost 2944 128 512 (0,0) (246169422077, 15399066779) (264101260162, 21130077999) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (264101260162, 21130077999) = (285149958503, 27296098751) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 768 (0,0) = (285149958503, 27296098751) :=
  @joinHigh rowCost 2816 128 640 (0,0) (264101260162, 21130077999) (285149958503, 27296098751) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (285149958503, 27296098751) = (295371019258, 33921448763) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 896 (0,0) = (295371019258, 33921448763) :=
  @joinHigh rowCost 2688 128 768 (0,0) (285149958503, 27296098751) (295371019258, 33921448763) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (295371019258, 33921448763) = (309451087166, 41050955619) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 1024 (0,0) = (309451087166, 41050955619) :=
  @joinHigh rowCost 2560 128 896 (0,0) (295371019258, 33921448763) (309451087166, 41050955619) throughHigh2688 high2560

end OppermannP2.HalfGreaves.Reduced.Initial50

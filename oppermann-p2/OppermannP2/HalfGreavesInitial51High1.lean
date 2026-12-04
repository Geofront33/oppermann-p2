import OppermannP2.HalfGreavesInitial51High0

namespace OppermannP2.HalfGreaves.Reduced.Initial51

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (241342570664, 14787038681) = (258922804081, 20284814031) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 640 (0,0) = (258922804081, 20284814031) :=
  @joinHigh rowCost 3072 128 512 (0,0) (241342570664, 14787038681) (258922804081, 20284814031) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (258922804081, 20284814031) = (279558782846, 26197027904) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 768 (0,0) = (279558782846, 26197027904) :=
  @joinHigh rowCost 2944 128 640 (0,0) (258922804081, 20284814031) (279558782846, 26197027904) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (279558782846, 26197027904) = (289579430646, 32546468977) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 896 (0,0) = (289579430646, 32546468977) :=
  @joinHigh rowCost 2816 128 768 (0,0) (279558782846, 26197027904) (289579430646, 32546468977) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (289579430646, 32546468977) = (303383418791, 39375458058) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 1024 (0,0) = (303383418791, 39375458058) :=
  @joinHigh rowCost 2688 128 896 (0,0) (289579430646, 32546468977) (303383418791, 39375458058) throughHigh2816 high2688

end OppermannP2.HalfGreaves.Reduced.Initial51

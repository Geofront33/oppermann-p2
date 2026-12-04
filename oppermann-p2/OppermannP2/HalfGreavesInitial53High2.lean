import OppermannP2.HalfGreavesInitial53High1

namespace OppermannP2.HalfGreaves.Reduced.Initial53

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (291934987893, 36318563635) = (299558731598, 42951299713) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 1152 (0,0) = (299558731598, 42951299713) :=
  @joinHigh rowCost 2816 128 1024 (0,0) (291934987893, 36318563635) (299558731598, 42951299713) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (299558731598, 42951299713) = (306986319350, 49915954365) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 1280 (0,0) = (306986319350, 49915954365) :=
  @joinHigh rowCost 2688 128 1152 (0,0) (299558731598, 42951299713) (306986319350, 49915954365) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (306986319350, 49915954365) = (316933812482, 57250277424) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 1408 (0,0) = (316933812482, 57250277424) :=
  @joinHigh rowCost 2560 128 1280 (0,0) (306986319350, 49915954365) (316933812482, 57250277424) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (316933812482, 57250277424) = (325689669192, 64989101327) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 1536 (0,0) = (325689669192, 64989101327) :=
  @joinHigh rowCost 2432 128 1408 (0,0) (316933812482, 57250277424) (325689669192, 64989101327) throughHigh2560 high2432

end OppermannP2.HalfGreaves.Reduced.Initial53

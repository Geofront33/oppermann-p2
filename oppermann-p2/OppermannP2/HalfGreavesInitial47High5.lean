import OppermannP2.HalfGreavesInitial47High4

namespace OppermannP2.HalfGreaves.Reduced.Initial47

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (418543734344, 187476977526) = (422648622701, 203352977630) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 2688 (0,0) = (422648622701, 203352977630) :=
  @joinHigh rowCost 512 128 2560 (0,0) (418543734344, 187476977526) (422648622701, 203352977630) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (422648622701, 203352977630) = (426420624921, 220006430326) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 2816 (0,0) = (426420624921, 220006430326) :=
  @joinHigh rowCost 384 128 2688 (0,0) (422648622701, 203352977630) (426420624921, 220006430326) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (426420624921, 220006430326) = (431596015510, 237511749974) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 2944 (0,0) = (431596015510, 237511749974) :=
  @joinHigh rowCost 256 128 2816 (0,0) (426420624921, 220006430326) (431596015510, 237511749974) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (431596015510, 237511749974) = (436844440563, 256013883059) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 3072 (0,0) = (436844440563, 256013883059) :=
  @joinHigh rowCost 128 128 2944 (0,0) (431596015510, 237511749974) (436844440563, 256013883059) throughHigh256 high128

end OppermannP2.HalfGreaves.Reduced.Initial47

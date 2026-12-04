import OppermannP2.HalfGreavesPilotHigh7

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high0 : highAcc 0 128 (403590397183, 290551547223) = (407066028532, 308553809661) := by decide +kernel

theorem throughHigh0 : highAcc 0 4224 (0,0) = (407066028532, 308553809661) :=
  @joinHigh 0 128 4096 (0,0) (403590397183, 290551547223) (407066028532, 308553809661) throughHigh128 high0


end OppermannP2.HalfGreaves.Pilot

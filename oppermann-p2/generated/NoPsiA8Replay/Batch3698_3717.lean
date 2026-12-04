import NoPsiA8Replay.Batch3696_3698
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3698 through 3712 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3712.bin"
replayA8NoPsiSnapshot 3712 through 3717 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3717.bin"
verifyA10NoPsiSlab row135 136,3699,3717,1805606485691 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3584

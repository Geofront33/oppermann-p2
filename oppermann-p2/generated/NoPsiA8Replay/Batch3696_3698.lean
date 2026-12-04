import NoPsiA8Replay.Batch3679_3696
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3584
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 3696 through 3698 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/3698.bin"
verifyA10NoPsiSlab row134 135,3680,3698,1799982812174 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3584

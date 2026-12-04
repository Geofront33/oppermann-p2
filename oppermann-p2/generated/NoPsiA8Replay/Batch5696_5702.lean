import NoPsiA8Replay.Batch5672_5696
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5696 through 5702 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5702.bin"
verifyA10NoPsiSlab row217 218,5673,5702,1751085473557 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5632

import NoPsiA8Replay.Batch2662_2676
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2676 through 2688 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2688.bin"
replayA8NoPsiSnapshot 2688 through 2690 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2690.bin"
verifyA10NoPsiSlab row74 75,2677,2690,1808382628044 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560

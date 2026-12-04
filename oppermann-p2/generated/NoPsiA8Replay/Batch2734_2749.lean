import NoPsiA8Replay.Batch2719_2734
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2734 through 2736 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2736.bin"
replayA8NoPsiSnapshot 2736 through 2749 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2749.bin"
verifyA10NoPsiSlab row78 79,2735,2749,1742570137144 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560

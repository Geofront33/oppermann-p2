import NoPsiA8Replay.Batch2676_2690
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2560
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2690 through 2704 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2704.bin"
verifyA10NoPsiSlab row75 76,2691,2704,1814588814182 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2560

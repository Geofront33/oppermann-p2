import NoPsiA8Replay.Batch2839_2854
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2854 through 2864 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2864.bin"
replayA8NoPsiSnapshot 2864 through 2869 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2869.bin"
verifyA10NoPsiSlab row86 87,2855,2869,1795185067507 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816

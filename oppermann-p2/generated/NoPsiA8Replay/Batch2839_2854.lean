import NoPsiA8Replay.Batch2824_2839
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2839 through 2848 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2848.bin"
replayA8NoPsiSnapshot 2848 through 2854 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2854.bin"
verifyA10NoPsiSlab row85 86,2840,2854,1789951998103 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816

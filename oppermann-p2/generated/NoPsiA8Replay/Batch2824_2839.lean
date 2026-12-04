import NoPsiA8Replay.Batch2816_2824
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2816
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2824 through 2832 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2832.bin"
replayA8NoPsiSnapshot 2832 through 2839 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2839.bin"
verifyA10NoPsiSlab row84 85,2825,2839,1782416405738 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2816

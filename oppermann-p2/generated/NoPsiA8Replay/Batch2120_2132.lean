import NoPsiA8Replay.Batch2108_2120
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2048
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2120 through 2128 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2128.bin"
replayA8NoPsiSnapshot 2128 through 2132 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2132.bin"
verifyA10NoPsiSlab row31 32,2121,2132,1732240567433 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2048

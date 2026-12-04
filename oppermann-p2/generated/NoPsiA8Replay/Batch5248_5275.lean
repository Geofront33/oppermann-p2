import NoPsiA8Replay.Batch5221_5248
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5120
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5248 through 5264 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5264.bin"
replayA8NoPsiSnapshot 5264 through 5275 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5275.bin"
verifyA10NoPsiSlab row202 203,5249,5275,1788788111128 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5120

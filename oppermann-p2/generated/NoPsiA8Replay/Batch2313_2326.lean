import NoPsiA8Replay.Batch2304_2313
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2313 through 2320 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2320.bin"
replayA8NoPsiSnapshot 2320 through 2326 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2326.bin"
verifyA10NoPsiSlab row47 48,2314,2326,1729560224413 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2304

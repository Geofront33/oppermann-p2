import NoPsiA8Replay.Batch2365_2378
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2378 through 2384 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2384.bin"
replayA8NoPsiSnapshot 2384 through 2391 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2391.bin"
verifyA10NoPsiSlab row52 53,2379,2391,1763239714026 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2304

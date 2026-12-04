import NoPsiA8Replay.Batch2469_2482
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2482 through 2495 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2495.bin"
verifyA10NoPsiSlab row60 61,2483,2495,1814263677922 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2304

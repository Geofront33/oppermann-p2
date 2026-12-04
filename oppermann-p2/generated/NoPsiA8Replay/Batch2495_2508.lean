import NoPsiA8Replay.Batch2482_2495
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block2304
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 2495 through 2496 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2496.bin"
replayA8NoPsiSnapshot 2496 through 2508 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/2508.bin"
verifyA10NoPsiSlab row61 62,2496,2508,1821112915556 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block2304

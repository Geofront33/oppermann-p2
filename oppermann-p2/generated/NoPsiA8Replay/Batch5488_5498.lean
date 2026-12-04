import NoPsiA8Replay.Batch5470_5488
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5488 through 5498 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5498.bin"
verifyA10NoPsiSlab row210 211,5471,5498,1794321326020 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5376

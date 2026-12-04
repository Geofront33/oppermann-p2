import NoPsiA8Replay.Batch5556_5584
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5376
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5584 through 5585 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5585.bin"
verifyA10NoPsiSlab row213 214,5557,5585,1768441133038 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5376

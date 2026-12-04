import NoPsiA8Replay.Batch5702_5728
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5632
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5728 through 5732 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5732.bin"
verifyA10NoPsiSlab row218 219,5703,5732,1757987434019 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5632

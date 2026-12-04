import NoPsiA8Replay.Batch5120_5140
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5120
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5140 through 5152 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5152.bin"
replayA8NoPsiSnapshot 5152 through 5167 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5167.bin"
verifyA10NoPsiSlab row198 199,5141,5167,1762593351688 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5120

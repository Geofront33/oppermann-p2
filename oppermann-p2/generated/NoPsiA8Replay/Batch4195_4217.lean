import NoPsiA8Replay.Batch4192_4195
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block4096
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4195 through 4208 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4208.bin"
replayA8NoPsiSnapshot 4208 through 4217 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4217.bin"
verifyA10NoPsiSlab row159 160,4196,4217,1771970932276 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block4096

import NoPsiA8Replay.Entry5120
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block5120
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 5120 through 5136 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5136.bin"
replayA8NoPsiSnapshot 5136 through 5140 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/5140.bin"
verifyA10NoPsiSlab row197 198,5114,5140,1755695197341 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block5120

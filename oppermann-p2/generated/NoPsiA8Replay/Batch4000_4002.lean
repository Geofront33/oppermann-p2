import NoPsiA8Replay.Batch3981_4000
import OppermannP2.Analytic.TailA10NoPsiCertificates

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
replayA8NoPsiSnapshot 4000 through 4002 from "generated-inputs/oppermann-tail-a8-no-psi-cert/starts/4002.bin"
verifyA10NoPsiSlab row149 150,3982,4002,1767316599392 from "generated-inputs/oppermann-tail-a8-no-psi-cert/maxima.bin"
end OppermannP2.TailA8Repriced.NoFinitePsi.Block3840
